//! Typed, resolved policy representation shared by native Rust emission
//! and the diagnostic short-circuit tape compiler.
use super::input::Claim;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolicyId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClaimSlot(pub usize);

#[derive(Clone, Copy)]
pub struct Client {
    pub group: Option<&'static str>,
    pub name: &'static str,
    pub fields: &'static [Claim],
    pub scopes: &'static [&'static str],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedAtom {
    Subject(&'static str),
    Member(ClaimSlot, &'static str),
}

/// Positive Boolean expression with provider, group, and claim names resolved
/// once to typed slot indices, and n-ary lists folded in source order into
/// binary nodes (erasing singleton wrappers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedExpr {
    Atom(ResolvedAtom),
    Both(Box<ResolvedExpr>, Box<ResolvedExpr>),
    Either(Box<ResolvedExpr>, Box<ResolvedExpr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedCondition {
    LoginOnly,
    Require(ResolvedExpr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedPolicy {
    pub id: PolicyId,
    pub provider: ProviderId,
    pub condition: ResolvedCondition,
}
