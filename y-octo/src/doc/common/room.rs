//! What a document that has no room for a struct says.

use crate::JwstCodecError;

/// The item arena holds as many items as an index names.
pub(crate) const TOO_MANY_ITEMS: &str = "the document holds too many items";
/// The type arena holds as many types as an index names.
pub(crate) const TOO_MANY_TYPES: &str = "the document holds too many types";
/// A timeline holds as many blocks as it takes.
pub(crate) const TOO_MANY_STRUCTS: &str = "the document holds too many structs";
/// The list of the candidates of a conflict scan is full.
pub(crate) const TOO_MANY_CANDIDATES: &str = "the conflict scan holds too many candidates";
/// A remote update exhausted its integration step budget.
pub(crate) const TOO_MANY_INTEGRATION_STEPS: &str = "remote update exceeds integration step budget";

#[cold]
#[inline(never)]
pub(crate) fn too_many_integration_steps() -> JwstCodecError {
    JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
}

/// Whether the store refused a struct or a deletion for room: the item arena,
/// the type arena, a timeline, or the candidates of a conflict scan took no
/// more. It takes the same struct once there is room; every other refusal is
/// of the struct itself (or of the per-call step budget, see
/// [`refused_for_step_budget`]).
pub(crate) fn refused_for_room(error: &JwstCodecError) -> bool {
    matches!(
        error,
        JwstCodecError::IncompleteDocument(message)
            if [
                TOO_MANY_ITEMS,
                TOO_MANY_TYPES,
                TOO_MANY_STRUCTS,
                TOO_MANY_CANDIDATES,
            ]
            .contains(&message.as_str())
    )
}

/// Whether the store refused a struct or a deletion because the per-call
/// remote integration step budget was exhausted.
pub(crate) fn refused_for_step_budget(error: &JwstCodecError) -> bool {
    matches!(error, JwstCodecError::IncompleteDocument(message) if message == TOO_MANY_INTEGRATION_STEPS)
}

impl JwstCodecError {
    /// Whether a remote update exhausted the remote integration step budget
    /// of the call ([crate::Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS] unless
    /// configured). The structs and deletions applied before stay committed:
    /// see [crate::Doc::apply_update] for what the caller does next.
    pub fn is_integration_step_budget(&self) -> bool {
        refused_for_step_budget(self)
    }
}
