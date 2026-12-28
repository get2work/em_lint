use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const REPO: &str = "https://github.com/get2work/em_lint";

fn binary(name: &str) -> String {
    format!("{name}{}", env::consts::EXE_SUFFIX)
}

pub(super) fn run(version: &str) -> Result<(), String> {
    let target = env::current_exe().map_err(|e| format!("cannot locate the running em_lint: {e}"))?;
    let path = env::var_os("PATH").ok_or("cannot find Cargo: PATH is unset")?;
    install(&target, version, &path, execute)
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
        if before.dev() != after.dev() || before.ino() != after.ino() {
            return false;
        }
    }
    before.len() == after.len() && before.modified().is_ok_and(|time| Some(time) == after.modified().ok())
}

fn install(
    target: &Path,
    version: &str,
    path: &OsStr,
    mut run: impl FnMut(&mut Command) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let name = binary("em_lint");
    if target.file_name() != Some(OsStr::new(&name)) || !target.is_absolute() {
        return Err(format!("refusing to replace {}; expected {name}", target.display()));
    }
    let original = regular(target)?;
    let dirs: Vec<_> = env::split_paths(path).filter(|dir| dir.is_absolute()).collect();
    let cargo = dirs
        .iter()
        .map(|dir| dir.join(binary("cargo")))
        .find(|p| p.is_file())
        .ok_or("cannot find Cargo in absolute PATH directories; install Rust and Cargo to update")?;
    let path = env::join_paths(&dirs).map_err(|e| format!("invalid PATH: {e}"))?;
    let stage = Stage::create(target.with_file_name(".em_lint.update"))?;
    let root = &stage.0;
    run(Command::new(cargo)
        .current_dir(root)
        .env("PATH", path)
        .args(["install", "--git", REPO, "--branch", "main", "--locked", "--root"])
        .arg(root)
        .arg("em_lint"))
    .map_err(|e| format!("cargo install failed: {e}"))?;

    let candidate = root.join("bin").join(name);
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

    #[test]
    fn only_publish_a_verified_build() {
        let temp = fixture("verify");
        let target = temp.0.join(binary("em_lint"));
        let root = temp.0.join(".em_lint.update");
        let candidate = root.join("bin").join(binary("em_lint"));
        let path = env::join_paths([Path::new("."), &temp.0]).unwrap();
        for (case, expected, steps) in [
            ("build", "cargo install failed", 1),
            ("version", "expected em_lint 1.2.3", 2),
            ("test", "--self-test failed", 3),
            ("changed", "changed during verification", 3),
            ("ok", "", 3),
        ] {
            let mut step = 0;
            let result = install(&target, "1.2.3", &path, |cmd| {
                assert_eq!(cmd.get_current_dir(), Some(root.as_path()));
                assert_eq!(fs::read_to_string(&target).unwrap(), "previous");
                let args: Vec<_> = cmd.get_args().collect();
                step += 1;
                if step == 1 {
                    assert_eq!(Path::new(cmd.get_program()), temp.0.join(binary("cargo")));
                    assert_eq!(args[..7], ["install", "--git", REPO, "--branch", "main", "--locked", "--root"]);
                    assert_eq!(args[7..], [root.as_os_str(), OsStr::new("em_lint")]);
                    if case == "build" {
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
            });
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
    fn reject_renamed_binary_relative_cargo_and_concurrent_update() {
        let temp = fixture("busy");
        let target = temp.0.join(binary("em_lint"));
        let attempt = |exe: &Path, path: &OsStr| install(exe, "1.2.3", path, |_| panic!()).unwrap_err();
        assert!(attempt(&temp.0.join(binary("cargo")), temp.0.as_os_str()).contains("refusing"));
        assert!(attempt(&target, OsStr::new(".")).contains("Cargo"));
        let busy = Stage::create(temp.0.join(".em_lint.update")).unwrap();
        assert!(attempt(&target, temp.0.as_os_str()).contains("another update"));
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
