use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const REPO: &str = "https://github.com/get2work/em_lint";

fn binary(name: &str) -> String {
    format!("{name}{}", env::consts::EXE_SUFFIX)
}

pub(super) fn run(version: &str, source: bool) -> Result<(), String> {
    let target = env::current_exe().map_err(|e| format!("cannot locate the running em_lint: {e}"))?;
    let path = if source { Some(env::var_os("PATH").ok_or("cannot find Cargo: PATH is unset")?) } else { None };
    install(&target, version, path.as_deref(), super::download_binary, execute)
}

struct Stage(PathBuf);

impl Stage {
    fn create(dir: PathBuf) -> Result<Self, String> {
        #[cfg(unix)]
        let created = std::os::unix::fs::DirBuilderExt::mode(&mut fs::DirBuilder::new(), 0o700).create(&dir);
        #[cfg(not(unix))]
        let created = fs::create_dir(&dir);
        created.map_err(|e| {
            if e.kind() == std::io::ErrorKind::AlreadyExists {
                format!("{} already exists; check for another update or an interrupted install", dir.display())
            } else {
                format!("cannot create update directory {}: {e}", dir.display())
            }
        })?;
        Ok(Self(dir))
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        if let Err(e) = fs::remove_dir_all(&self.0) {
            eprintln!("warning: cannot clean up {}: {e}", self.0.display());
        }
    }
}

fn execute(cmd: &mut Command) -> Result<Vec<u8>, String> {
    let output = cmd.output().map_err(|e| format!("cannot run {}: {e}", Path::new(cmd.get_program()).display()))?;
    if !output.status.success() {
        let details = if output.stderr.is_empty() { &output.stdout } else { &output.stderr };
        return Err(format!("{}: {}", output.status, String::from_utf8_lossy(details).trim()));
    }
    Ok(output.stdout)
}

fn regular(path: &Path) -> Result<fs::Metadata, String> {
    let meta = path.symlink_metadata().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("not a regular file: {}", path.display()));
    }
    Ok(meta)
}

fn unchanged(before: &fs::Metadata, after: &fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if before.dev() != after.dev() || before.ino() != after.ino() || before.mode() != after.mode() {
            return false;
        }
    }
    before.len() == after.len() && before.modified().is_ok_and(|time| Some(time) == after.modified().ok())
}

fn build(
    root: &Path,
    version: &str,
    path: &OsStr,
    run: impl FnOnce(&mut Command) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let dirs: Vec<_> = env::split_paths(path).filter(|dir| dir.is_absolute()).collect();
    let cargo = dirs
        .iter()
        .map(|dir| dir.join(binary("cargo")))
        .find(|p| p.is_file())
        .ok_or("cannot find Cargo in absolute PATH directories; install Rust and Cargo to update")?;
    let path = env::join_paths(&dirs).map_err(|e| format!("invalid PATH: {e}"))?;
    run(Command::new(cargo)
        .current_dir(root)
        .env("PATH", path)
        .args(["install", "--git", REPO, "--tag", &format!("v{version}"), "--locked", "--root"])
        .arg(root)
        .arg("em_lint"))
    .map_err(|e| format!("cargo install failed: {e}"))?;
    Ok(())
}

fn install(
    target: &Path,
    version: &str,
    cargo_path: Option<&OsStr>,
    download: impl FnOnce(&str, &Path) -> Result<(), String>,
    mut run: impl FnMut(&mut Command) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    if super::version(version).is_none() {
        return Err("invalid em_lint release version".to_owned());
    }
    let name = binary("em_lint");
    if target.file_name() != Some(OsStr::new(&name)) || !target.is_absolute() {
        return Err(format!("refusing to replace {}; expected {name}", target.display()));
    }
    let original = regular(target)?;
    let stage = Stage::create(target.with_file_name(".em_lint.update"))?;
    let root = &stage.0;
    let candidate = if let Some(path) = cargo_path {
        build(root, version, path, &mut run)?;
        root.join("bin").join(name)
    } else {
        let candidate = root.join(name);
        download(version, &candidate)?;
        candidate
    };
    let built = regular(&candidate)?;
    let mut check = |arg: &str| {
        run(Command::new(&candidate).current_dir(root).arg(arg)).map_err(|e| format!("new em_lint {arg} failed: {e}"))
    };
    let output = check("--version")?;
    let reported = String::from_utf8_lossy(&output);
    if reported.trim_end() != format!("em_lint {version}") {
        return Err(format!("expected em_lint {version}, got {:?}; check for updates again", reported.trim_end()));
    }
    check("--self-test")?;
    if !unchanged(&built, &regular(&candidate)?) {
        return Err("new em_lint changed during verification".to_owned());
    }
    if !unchanged(&original, &regular(target)?) {
        return Err(format!("{} changed during the update; refusing to replace it", target.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = original.permissions().mode() & 0o777;
        fs::set_permissions(&candidate, fs::Permissions::from_mode(mode))
            .map_err(|e| format!("cannot set permissions on {}: {e}", candidate.display()))?;
    }
    replace(target, &candidate)
}

#[cfg(not(windows))]
fn replace(target: &Path, candidate: &Path) -> Result<(), String> {
    fs::rename(candidate, target).map_err(|e| format!("cannot replace {}: {e}", target.display()))
}

#[cfg(windows)]
fn replace(target: &Path, candidate: &Path) -> Result<(), String> {
    let backup = target.with_file_name(format!(".em_lint.previous-{}.exe", std::process::id()));
    // Reserve the name without overwriting anything and test hard-link support before moving the running image.
    fs::hard_link(candidate, &backup).map_err(|e| format!("cannot reserve backup {}: {e}", backup.display()))?;
    if let Err(e) = fs::rename(target, &backup) {
        let _ = fs::remove_file(&backup);
        return Err(format!("cannot move {} to {}: {e}", target.display(), backup.display()));
    }
    publish(target, candidate, &backup)
}

#[cfg(windows)]
fn publish(target: &Path, candidate: &Path, backup: &Path) -> Result<(), String> {
    if let Err(e) = fs::hard_link(candidate, target) {
        let rollback = match fs::hard_link(backup, target) {
            Ok(()) => "previous version restored".to_owned(),
            Err(error) => format!("could not restore previous version: {error}"),
        };
        return Err(format!("cannot install {}: {e}; {rollback}; backup: {}", target.display(), backup.display()));
    }
    eprintln!("Previous version left at {}; remove it after all old processes exit.", backup.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(label: &str) -> Stage {
        let dir = env::current_exe().unwrap().with_file_name(format!("install-{label}-{}", std::process::id()));
        let temp = Stage::create(dir).unwrap();
        fs::write(temp.0.join(binary("cargo")), "mock").unwrap();
        fs::write(temp.0.join(binary("em_lint")), "previous").unwrap();
        temp
    }

    fn verify_install(source: bool) {
        let temp = fixture(if source { "source" } else { "binary" });
        let target = temp.0.join(binary("em_lint"));
        let root = temp.0.join(".em_lint.update");
        let candidate = if source { root.join("bin") } else { root.clone() }.join(binary("em_lint"));
        let path = env::join_paths([Path::new("."), &temp.0]).unwrap();
        let failure = if source { "cargo install failed" } else { "download failed" };
        for (case, expected, steps) in [
            ("prepare", failure, 1),
            ("version", "expected em_lint 1.2.3", 2),
            ("test", "--self-test failed", 3),
            ("changed", "changed during verification", 3),
            ("ok", "", 3),
        ] {
            let download = |version: &str, dest: &Path| {
                assert!(!source);
                assert_eq!(version, "1.2.3");
                assert_eq!(dest, candidate);
                assert!(!dest.exists());
                fs::write(dest, "new").unwrap();
                if case == "prepare" {
                    return Err("download failed".into());
                }
                Ok(())
            };
            let mut step = usize::from(!source);
            let run = |cmd: &mut Command| {
                assert_eq!(cmd.get_current_dir(), Some(root.as_path()));
                assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
                let args: Vec<_> = cmd.get_args().collect();
                step += 1;
                if step == 1 {
                    assert_eq!(Path::new(cmd.get_program()), temp.0.join(binary("cargo")));
                    assert_eq!(args[..7], ["install", "--git", REPO, "--tag", "v1.2.3", "--locked", "--root"]);
                    assert_eq!(args[7..], [root.as_os_str(), OsStr::new("em_lint")]);
                    if case == "prepare" {
                        return Err("failed".into());
                    }
                    fs::create_dir(root.join("bin")).unwrap();
                    fs::write(&candidate, "new").unwrap();
                    return Ok(Vec::new());
                }
                assert_eq!(Path::new(cmd.get_program()), candidate);
                if step == 2 {
                    assert_eq!(args, ["--version"]);
                    let version = if case == "version" { "1.2.30" } else { "1.2.3" };
                    return Ok(format!("em_lint {version}\r\n").into_bytes());
                }
                assert_eq!(args, ["--self-test"]);
                if case == "test" {
                    return Err("failed".into());
                }
                if case == "changed" {
                    fs::write(&candidate, "different").unwrap();
                }
                Ok(Vec::new())
            };
            let result = install(&target, "1.2.3", source.then_some(path.as_os_str()), download, run);
            assert_eq!(step, steps);
            if case == "ok" {
                result.unwrap();
                assert_eq!(fs::read_to_string(&target).unwrap(), "new");
            } else {
                let error = result.unwrap_err();
                assert!(error.contains(expected), "{error}");
                assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
            }
            assert!(!root.exists());
        }
    }

    #[test]
    fn only_publish_a_verified_build() {
        verify_install(true);
    }

    #[test]
    fn only_publish_a_verified_download_without_cargo() {
        verify_install(false);
    }

    #[cfg(unix)]
    #[test]
    fn preserve_only_ordinary_permissions_after_verification() {
        use std::os::unix::fs::PermissionsExt;

        let temp = fixture("permissions");
        let target = temp.0.join(binary("em_lint"));
        let mode = |path: &Path| path.metadata().unwrap().permissions().mode() & 0o7777;
        for (before, expected) in [(0o755, 0o755), (0o7755, 0o755), (0o750, 0o750)] {
            fs::set_permissions(&target, fs::Permissions::from_mode(before)).unwrap();
            assert_eq!(mode(&target), before);
            let download = |_: &str, dest: &Path| {
                fs::write(dest, "new").unwrap();
                fs::set_permissions(dest, fs::Permissions::from_mode(0o700)).unwrap();
                Ok(())
            };
            let run = |cmd: &mut Command| {
                assert_eq!(mode(Path::new(cmd.get_program())), 0o700);
                assert_eq!(mode(&target), before);
                Ok(b"em_lint 1.2.3\n".to_vec())
            };
            install(&target, "1.2.3", None, download, run).unwrap();
            assert_eq!(mode(&target), expected);
        }
    }

    #[cfg(unix)]
    #[test]
    fn reject_target_permission_change_during_verification() {
        use std::os::unix::fs::PermissionsExt;

        let temp = fixture("chmod");
        let target = temp.0.join(binary("em_lint"));
        fs::set_permissions(&target, fs::Permissions::from_mode(0o755)).unwrap();
        let download = |_: &str, dest: &Path| {
            fs::write(dest, "new").unwrap();
            Ok(())
        };
        let run = |_: &mut Command| {
            fs::set_permissions(&target, fs::Permissions::from_mode(0o700)).unwrap();
            Ok(b"em_lint 1.2.3\n".to_vec())
        };
        let error = install(&target, "1.2.3", None, download, run).unwrap_err();
        assert!(error.contains("changed during the update"), "{error}");
        assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
    }

    #[test]
    fn reject_renamed_binary_relative_cargo_and_concurrent_update() {
        let temp = fixture("busy");
        let target = temp.0.join(binary("em_lint"));
        let attempt = |exe: &Path, version: &str, path: Option<&OsStr>| {
            install(exe, version, path, |_, _| panic!(), |_| panic!()).unwrap_err()
        };
        assert!(attempt(&target, "1.2.3", Some(OsStr::new("."))).contains("Cargo"));
        let busy = Stage::create(temp.0.join(".em_lint.update")).unwrap();
        for path in [None, Some(temp.0.as_os_str())] {
            assert!(attempt(&target, "1.2.3-beta", path).contains("invalid"));
            assert!(attempt(&temp.0.join(binary("cargo")), "1.2.3", path).contains("refusing"));
            assert!(attempt(&target, "1.2.3", path).contains("another update"));
        }
        assert!(busy.0.exists());
        assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
    }

    #[cfg(windows)]
    #[test]
    fn restore_without_overwriting_a_new_file() {
        let temp = fixture("rollback");
        let target = temp.0.join(binary("em_lint"));
        let backup = temp.0.join("backup");
        let missing = temp.0.join("missing");
        fs::rename(&target, &backup).unwrap();
        assert!(publish(&target, &missing, &backup).unwrap_err().contains("restored"));
        assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
        fs::rename(&target, temp.0.join("restored")).unwrap();
        fs::write(&target, "unrelated").unwrap();
        assert!(publish(&target, &missing, &backup).unwrap_err().contains("could not restore"));
        assert_eq!(fs::read_to_string(&target).unwrap(), "unrelated");
        assert_eq!(fs::read_to_string(&backup).unwrap(), "previous");
    }
}
