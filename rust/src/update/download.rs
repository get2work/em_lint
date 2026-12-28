use std::env;
use std::fs::File;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use sha2::{Digest, Sha256};

const LATEST: &str = "https://api.github.com/repos/get2work/em_lint/releases/latest";
const ASSETS: &str = "https://github.com/get2work/em_lint/releases/download";
const RELEASE_LIMIT: usize = 1024 * 1024;
const CHECKSUM_LIMIT: usize = 64 * 1024;
const BINARY_LIMIT: usize = 64 * 1024 * 1024;

fn curl(url: &str, limit: usize, timeout: Duration) -> Command {
    #[cfg(windows)]
    let program = Path::new(r"C:\Windows\System32\curl.exe");
    #[cfg(not(windows))]
    let program = Path::new("/usr/bin/curl");
    let mut cmd = Command::new(program);
    cmd.current_dir(program.parent().unwrap()).env_clear();
    #[cfg(windows)]
    cmd.env("SystemRoot", r"C:\Windows");
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .args(["--disable", "--silent", "--fail", "--proto", "=https", "--tlsv1.2"])
        .args(["--user-agent", concat!("em_lint/", env!("CARGO_PKG_VERSION"))])
        .arg("--max-time")
        .arg(timeout.as_secs_f64().to_string())
        .arg("--max-filesize")
        .arg(limit.to_string())
        .args(["--write-out", "%{http_code}"]);
    if url.starts_with(ASSETS) {
        cmd.args(["--location", "--max-redirs", "5", "--proto-redir", "=https"]);
    }
    cmd.arg(url);
    cmd
}

fn body(mut bytes: Vec<u8>, limit: usize) -> Option<Vec<u8>> {
    if bytes.len() > limit + 3 || !bytes.ends_with(b"200") {
        return None;
    }
    bytes.truncate(bytes.len() - 3);
    Some(bytes)
}

fn fetch(url: &str, limit: usize, timeout: Duration) -> Result<Vec<u8>, &'static str> {
    let failed = "cannot download from GitHub";
    let start = Instant::now();
    let mut child = curl(url, limit, timeout).spawn().map_err(|_| "cannot start system curl")?;
    let pipe = child.stdout.take().unwrap();
    let reader = thread::Builder::new().spawn(move || {
        let mut bytes = Vec::new();
        pipe.take(limit as u64 + 4).read_to_end(&mut bytes)?;
        Ok::<_, io::Error>(bytes)
    });
    if let Ok(reader) = reader {
        while start.elapsed() < timeout {
            match child.try_wait() {
                Ok(Some(status)) if status.success() => {
                    return reader.join().ok().and_then(Result::ok).and_then(|data| body(data, limit)).ok_or(failed);
                }
                Ok(Some(_)) => return Err(failed),
                Ok(None) => thread::sleep(Duration::from_millis(10)),
                Err(_) => break,
            }
        }
    }
    let _ = child.kill();
    let _ = child.wait();
    Err(failed)
}

pub(super) fn release(timeout: Duration) -> Result<String, &'static str> {
    String::from_utf8(fetch(LATEST, RELEASE_LIMIT, timeout)?).map_err(|_| "invalid GitHub release metadata")
}

fn binary_name(arch: &str, os: &str) -> Option<&'static str> {
    match (arch, os) {
        ("x86_64", "windows") => Some("em_lint-windows-x64.exe"),
        ("x86_64", "linux") => Some("em_lint-linux-x64"),
        _ => None,
    }
}

fn checksum<'a>(bytes: &'a [u8], name: &str) -> Option<&'a str> {
    let mut found = None;
    for line in std::str::from_utf8(bytes).ok()?.lines() {
        let (hash, rest) = line.split_at_checked(64)?;
        let file = rest.strip_prefix("  ").or_else(|| rest.strip_prefix(" *"))?;
        if !hash.bytes().all(|b| b.is_ascii_hexdigit()) || file.is_empty() {
            return None;
        }
        if file == name && found.replace(hash).is_some() {
            return None;
        }
    }
    found
}

fn save(target: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut options = File::options();
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.create_new(true).write(true).open(target)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    #[cfg(unix)]
    file.set_permissions(std::os::unix::fs::PermissionsExt::from_mode(0o700))?;
    Ok(())
}

fn stage_binary(
    version: &str,
    target: &Path,
    name: &str,
    mut get: impl FnMut(&str, usize, Duration) -> Result<Vec<u8>, &'static str>,
) -> Result<(), String> {
    if super::version(version).is_none() {
        return Err("invalid em_lint release version".to_owned());
    }
    let base = format!("{ASSETS}/v{version}");
    let sums = get(&format!("{base}/SHA256SUMS.txt"), CHECKSUM_LIMIT, Duration::from_secs(15))
        .map_err(|e| format!("SHA256SUMS.txt: {e}"))?;
    let expected = checksum(&sums, name).ok_or_else(|| format!("missing, invalid or duplicate SHA-256 for {name}"))?;
    let bytes =
        get(&format!("{base}/{name}"), BINARY_LIMIT, Duration::from_secs(120)).map_err(|e| format!("{name}: {e}"))?;
    if bytes.is_empty() || !format!("{:x}", Sha256::digest(&bytes)).eq_ignore_ascii_case(expected) {
        return Err(format!("SHA-256 verification failed for {name}"));
    }
    save(target, &bytes).map_err(|e| format!("cannot save {}: {e}", target.display()))
}

pub(crate) fn download_binary(version: &str, target: &Path) -> Result<(), String> {
    let name = binary_name(env::consts::ARCH, env::consts::OS)
        .ok_or("no prebuilt em_lint for this target; use --update --source with Cargo")?;
    stage_binary(version, target, name, fetch)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::time::SystemTime;

    const HASH: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    const NAME: &str = "em_lint-linux-x64";

    #[test]
    fn fixed_system_requests_and_bounded_responses() {
        assert_eq!(LATEST, "https://api.github.com/repos/get2work/em_lint/releases/latest");
        let asset = format!("{ASSETS}/v1.2.3/{NAME}");
        for url in [LATEST, &asset] {
            let cmd = curl(url, 1024, Duration::from_millis(900));
            let path = Path::new(cmd.get_program());
            assert!(path.is_absolute());
            assert_eq!(cmd.get_current_dir(), path.parent());
            let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
            assert_eq!(args[0], "--disable");
            assert_eq!(args.last(), Some(&url));
            assert!(!args.contains(&"--insecure"));
            assert!(args.windows(2).any(|a| a == ["--proto", "=https"]));
            assert!(args.windows(2).any(|a| a == ["--max-time", "0.9"]));
            assert!(args.windows(2).any(|a| a == ["--max-filesize", "1024"]));
            assert!(args.windows(2).any(|a| a == ["--write-out", "%{http_code}"]));
            assert!(args.windows(2).any(|a| a[0] == "--user-agent" && a[1].starts_with("em_lint/")));
            assert_eq!(args.contains(&"--location"), url != LATEST);
            if url != LATEST {
                assert!(args.windows(2).any(|a| a == ["--proto-redir", "=https"]));
                assert!(args.windows(2).any(|a| a == ["--max-redirs", "5"]));
            }
        }
        for invalid in ["", "x", "x000", "x201", "x206", "x301", "x404", "x500", "xx200"] {
            assert!(body(invalid.as_bytes().to_vec(), 1).is_none(), "{invalid}");
        }
        assert_eq!(body(b"\x00\xff\r\n200".to_vec(), 4).unwrap(), b"\x00\xff\r\n");
    }

    #[test]
    fn exact_target_and_checksum() {
        assert_eq!(binary_name("x86_64", "windows"), Some("em_lint-windows-x64.exe"));
        assert_eq!(binary_name("x86_64", "linux"), Some(NAME));
        for (arch, os) in [("x86", "windows"), ("aarch64", "linux"), ("x86_64", "macos")] {
            assert_eq!(binary_name(arch, os), None);
        }
        let entry = format!("{HASH}  {NAME}");
        let both = format!("{HASH}  {NAME}.tar.gz\r\n{HASH} *{NAME}\r\n");
        assert_eq!(checksum(both.as_bytes(), NAME), Some(HASH));
        for invalid in [
            String::new(),
            format!("{entry}\n{entry}"),
            format!("{entry}\n{both}"),
            format!("{entry}.zip"),
            format!("{entry} "),
            format!("{HASH}  ./{NAME}"),
            format!("{HASH} {NAME}"),
            format!("{HASH}\t {NAME}"),
            format!("{HASH}0  {NAME}"),
            format!("{}  {NAME}", &HASH[..63]),
            format!("{}é  {NAME}", &HASH[..63]),
            entry.replace('b', "g"),
        ] {
            assert_eq!(checksum(invalid.as_bytes(), NAME), None, "{invalid}");
        }
        assert_eq!(checksum(b"\xff", NAME), None);
    }

    #[test]
    fn only_stage_verified_bytes_from_pinned_assets() {
        let id = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let target = env::current_exe().unwrap().with_file_name(format!("download-{id}"));
        assert!(stage_binary("../main", &target, NAME, |_, _, _| panic!()).is_err());
        let base = "https://github.com/get2work/em_lint/releases/download/v1.2.3";
        let sums = format!("{}  {NAME}\n", HASH.to_uppercase());
        let cases = [("offline", 1), ("missing", 1), ("error", 2), ("mismatch", 2), ("ok", 2), ("existing", 2)];
        for (case, expected_steps) in cases {
            let mut step = 0;
            let result = stage_binary("1.2.3", &target, NAME, |url, limit, timeout| {
                assert_eq!(target.exists(), case == "existing");
                step += 1;
                if step == 1 {
                    assert_eq!(url, format!("{base}/SHA256SUMS.txt"));
                    assert_eq!((limit, timeout), (CHECKSUM_LIMIT, Duration::from_secs(15)));
                    return match case {
                        "offline" => Err("offline"),
                        "missing" => Ok(Vec::new()),
                        _ => Ok(sums.as_bytes().to_vec()),
                    };
                }
                assert_eq!(url, format!("{base}/{NAME}"));
                assert_eq!((limit, timeout), (BINARY_LIMIT, Duration::from_secs(120)));
                match case {
                    "error" => Err("offline"),
                    "mismatch" => Ok(b"abd".to_vec()),
                    _ => Ok(b"abc".to_vec()),
                }
            });
            assert_eq!(step, expected_steps);
            assert_eq!(result.is_ok(), case == "ok", "{case}: {result:?}");
            if case == "ok" || case == "existing" {
                assert_eq!(fs::read(&target).unwrap(), b"abc");
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    assert_eq!(target.metadata().unwrap().permissions().mode() & 0o777, 0o700);
                }
            } else {
                assert!(!target.exists());
            }
        }
    }
}
