#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (!present
    || match actual { Some(digest) => digest@ == expected@, None => false })))]
pub fn may_restore(present: bool, actual: Option<&str>, expected: &str) -> bool {
    !present
        || match actual {
            Some(digest) => digest == expected,
            None => false,
        }
}

#[cfg(not(verus_keep_ghost))]
use crate::util::*;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeSet, fs, path::Path};
#[cfg(not(verus_keep_ghost))]
pub const HISTORY: &str = ".mathesis/collection-history.json";
#[cfg(not(verus_keep_ghost))]
pub fn files(root: &Path, work: &str) -> Result<Value> {
    let marker = root.join(HISTORY);
    if !present(&marker) {
        require(
            !present(&root.join("versions")),
            "versions require a publisher collection-history record",
        )?;
        return Ok(serde_json::json!({}));
    }
    safe(root, HISTORY)?;
    let record = json(&marker)?;
    require(
        record["schema"] == "mathesis.collection-history.v1"
            && record["work"] == work
            && matches(
                r"^(?:[a-f0-9]{40}|[a-f0-9]{64})$",
                string(&record["source_commit"])?,
            ),
        "collection-history source identity differs",
    )?;
    let hashes = object(&record["sha256"])?;
    require(
        !hashes.is_empty(),
        "collection-history requires frozen snapshots",
    )?;
    for (name, expected) in hashes {
        let parts: Vec<_> = name.split('/').collect();
        require(
            relative(name)
                && parts.len() >= 3
                && parts[0] == "versions"
                && matches(r"^v[1-9][0-9]*$", parts[1])
                && matches(r"^[a-f0-9]{64}$", string(expected)?),
            "invalid collection-history path or digest",
        )?;
        let path = safe(root, name)?;
        require(
            path.is_file() && digest(&path)? == string(expected)?,
            format!("collection-history bytes differ: {name}"),
        )?;
    }
    let mut actual = BTreeSet::new();
    for path in entries(&root.join("versions"))? {
        let name = path
            .strip_prefix(root)
            .map_err(|e| invalid(e.to_string()))?
            .to_string_lossy()
            .to_string();
        if path.is_file() || fs::symlink_metadata(&path)?.file_type().is_symlink() {
            actual.insert(name.clone());
        } else if path.is_dir() {
            let prefix = format!("{name}/");
            require(
                hashes.keys().any(|n| n.starts_with(&prefix)),
                "unlisted collection-history directory",
            )?;
        }
    }
    require(
        actual == hashes.keys().cloned().collect(),
        "unlisted or missing collection-history snapshot",
    )?;
    Ok(record["sha256"].clone())
}
/// A frozen same-version publication can retain the repository's renamed address.
/// This is routing provenance only; it never replaces the current paper record.
#[cfg(not(verus_keep_ghost))]
pub fn repository(root: &Path, work: &Value, repo: &str) -> Result<()> {
    let original = format!("mathesis-papers/{}", string(&work["repository_name"])?);
    if repo == original {
        return Ok(());
    }
    let hashes = files(root, string(&work["work"])?)?;
    let version = work["current_version"]
        .as_u64()
        .filter(|n| *n > 0)
        .ok_or_else(|| invalid("paper has no current version"))?;
    let name = format!("versions/v{version}/publication/paper.json");
    require(
        object(&hashes)?.contains_key(&name),
        "site repository differs; no frozen same-version publication alias",
    )?;
    let publication = json(&safe(root, &name)?)?;
    let published = &publication["work"];
    require(
        published["work"] == work["work"]
            && published["current_version"] == work["current_version"]
            && repo == format!("mathesis-papers/{}", string(&published["repository_name"])?),
        "site repository differs from the same-version publication",
    )?;
    Ok(())
}
/// Public routing is supplied independently of the tbook registration/source
/// repository. Both addresses must have the existing publication provenance.
#[cfg(not(verus_keep_ghost))]
pub fn routing(root: &Path, work: &Value, base: &str) -> Result<String> {
    let name = base
        .strip_prefix("https://papers.trureturing.org/")
        .and_then(|s| s.strip_suffix('/'))
        .filter(|s| matches(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$", s) && relative(s))
        .ok_or_else(|| invalid("invalid Mathesis publication base_url"))?;
    let repo = format!("mathesis-papers/{name}");
    repository(root, work, &repo)?;
    Ok(repo)
}
#[cfg(not(verus_keep_ghost))]
pub fn emit(root: &Path, out: &Path, work: &str) -> Result<Value> {
    let hashes = files(root, work)?;
    // Check every collision before copying any historical file.
    for (name, expected) in object(&hashes)? {
        let dest = safe(out, name)?;
        let exists = present(&dest);
        let actual = if exists && dest.is_file() {
            Some(digest(&dest)?)
        } else {
            None
        };
        require(
            may_restore(exists, actual.as_deref(), string(expected)?),
            "built content conflicts with a historical version",
        )?;
    }
    for name in object(&hashes)?.keys() {
        let dest = safe(out, name)?;
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::copy(safe(root, name)?, dest)?;
    }
    Ok(hashes)
}
