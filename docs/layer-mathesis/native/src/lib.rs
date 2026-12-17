#![allow(unexpected_cfgs)]
//! Mathesis-owned adaptation. The installed tbook remains the book engine.
#[cfg(not(verus_keep_ghost))]
pub mod book;
#[cfg(not(verus_keep_ghost))]
pub mod harness;
pub mod history;
pub mod layout;
#[cfg(not(verus_keep_ghost))]
pub mod media;
#[cfg(not(verus_keep_ghost))]
pub mod migration;
pub mod paper;
pub mod policy;
#[cfg(not(verus_keep_ghost))]
pub mod proof;
#[cfg(not(verus_keep_ghost))]
pub mod requests;
#[cfg(not(verus_keep_ghost))]
pub mod site;
#[cfg(not(verus_keep_ghost))]
pub mod util;
#[cfg(not(verus_keep_ghost))]
pub use util::{Error, Result};
