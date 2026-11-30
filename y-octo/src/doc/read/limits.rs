use thiserror::Error;

use crate::JwstCodecError;

/// Resource budgets enforced while scanning and integrating an Update V1
/// payload into a [`ReadDoc`](super::ReadDoc).
///
/// Phase-2 integration also bounds conflict scans, client-index slot shifts,
/// ancestor checks, and subtree deletions to a step budget proportional to
/// [`Self::max_structs`], failing with
/// `ReadError::ResourceLimit("integration steps")` on pathological inputs.
#[derive(Debug, Clone)]
pub struct ReadLimits {
    pub max_input_bytes: usize,
    pub max_structs: usize,
    pub max_clients: usize,
    pub max_collection_entries: usize,
    /// Deepest `Any` nesting accepted, [crate::Any::DEFAULT_MAX_DEPTH] by
    /// default. Values above [crate::Any::MAX_CONFIGURABLE_DEPTH] act as that
    /// limit, and 0 accepts scalars and empty containers only. Deeper values
    /// fail with `ReadError::ResourceLimit("Any nesting depth")`. Yjs puts no
    /// limit on the wire, so trusted callers reading deeper documents raise it
    /// here.
    pub max_any_depth: usize,
    pub max_content_bytes: usize,
}

impl ReadLimits {
    pub(crate) const DEFAULT_MAX_STRUCTS: usize = 2_000_000;
}

impl Default for ReadLimits {
    fn default() -> Self {
        Self {
            max_input_bytes: 1 << 30,
            max_structs: Self::DEFAULT_MAX_STRUCTS,
            max_clients: 100_000,
            max_collection_entries: 10_000_000,
            max_any_depth: crate::Any::DEFAULT_MAX_DEPTH,
            max_content_bytes: 1 << 30,
        }
    }
}

#[derive(Debug, Error)]
pub enum ReadError {
    #[error("invalid update: {0}")]
    InvalidUpdate(#[source] JwstCodecError),
    #[error("incomplete snapshot: {0}")]
    IncompleteSnapshot(&'static str),
    #[error("read resource limit exceeded: {0}")]
    ResourceLimit(&'static str),
}

impl From<JwstCodecError> for ReadError {
    fn from(value: JwstCodecError) -> Self {
        Self::InvalidUpdate(value)
    }
}
