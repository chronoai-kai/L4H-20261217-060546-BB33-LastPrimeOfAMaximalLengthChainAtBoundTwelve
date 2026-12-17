//! Admission and preservation decisions shared by the native paper commands and Verus.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (!paper_exists && !book_exists)))]
pub fn fresh_paper(paper_exists: bool, book_exists: bool) -> bool {
    !paper_exists && !book_exists
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (!present
    || path@ == "README.md"@ || path@ == "CONTRIBUTING.md"@ || path@ == "CHANGELOG.md"@
    || path@ == "LICENSES/CC-BY-4.0.txt"@)))]
pub fn may_import(present: bool, path: &str) -> bool {
    !present
        || path == "README.md"
        || path == "CONTRIBUTING.md"
        || path == "CHANGELOG.md"
        || path == "LICENSES/CC-BY-4.0.txt"
}

pub enum Release {
    Prepare,
    WrongTag,
    OutputExists,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action matches Release::WrongTag) <==> (tag@ != version_tag@ && tag@ != repository_tag@),
    (action matches Release::OutputExists) <==> (tag@ == version_tag@ || tag@ == repository_tag@) && output_exists,
    (action matches Release::Prepare) <==> (tag@ == version_tag@ || tag@ == repository_tag@) && !output_exists,
))]
pub fn release(tag: &str, version_tag: &str, repository_tag: &str, output_exists: bool) -> Release {
    if tag != version_tag && tag != repository_tag {
        Release::WrongTag
    } else if output_exists {
        Release::OutputExists
    } else {
        Release::Prepare
    }
}
