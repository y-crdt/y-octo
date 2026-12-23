use std::{borrow::Cow, sync::Arc};

use smol_str::SmolStr;

mod sealed {
    pub trait Sealed {
        fn session_str(&self) -> &str;
    }
}

pub(super) use sealed::Sealed;

/// A string that a [`DocSession`](super::DocSession) can read while it holds
/// the document lock.
///
/// This trait is sealed: it covers `str`, `String`, `Box<str>`, `Arc<str>`,
/// `Cow<str>`, `SmolStr` and references to them. Reading these runs no code of
/// the caller, which could otherwise use the document again under its own
/// lock. A type with its own `AsRef<str>` does not qualify:
///
/// ```compile_fail,E0277
/// use y_octo::{DocSession, TypeTarget};
///
/// struct Custom;
///
/// impl AsRef<str> for Custom {
///     fn as_ref(&self) -> &str {
///         "a"
///     }
/// }
///
/// fn verify(session: &DocSession<()>, target: &TypeTarget) -> bool {
///     session.verify_array_str_slice(target, 1, 0, &[Custom]).unwrap()
/// }
/// ```
pub trait SessionStr: Sealed {}

impl<T: Sealed + ?Sized> SessionStr for T {}

impl Sealed for str {
    #[inline]
    fn session_str(&self) -> &str {
        self
    }
}

impl<T: Sealed + ?Sized> Sealed for &T {
    #[inline]
    fn session_str(&self) -> &str {
        (**self).session_str()
    }
}

macro_rules! impl_sealed {
    ($($ty:ty),* $(,)?) => {
        $(
            impl Sealed for $ty {
                #[inline]
                fn session_str(&self) -> &str {
                    self
                }
            }
        )*
    };
}

impl_sealed!(String, Box<str>, Arc<str>, Cow<'_, str>, SmolStr);
