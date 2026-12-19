//! Plain data shared by the site declaration, build host and claim extractor.
type Text = &'static str;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClaimSource {
    IdToken,
    UserInfo,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClaimType {
    String,
    StringList,
}
#[derive(Debug, Clone, Copy)]
pub struct Claim {
    pub name: Text,
    pub source: ClaimSource,
    pub kind: ClaimType,
    pub requires: &'static [Text],
}

#[derive(Debug, Clone, Copy)]
pub enum Expr {
    Group(Text),
    Claim(Text, Text),
    All(&'static [Expr]),
    Any(&'static [Expr]),
}

#[derive(Debug, Clone, Copy)]
pub enum Condition {
    LoginOnly,
    Require(Expr),
}

// IDs include intervening forwardAuth policies. Keep the original names
// independently of the indices in SITE so the build can check the binding.
#[derive(Debug, Clone, Copy)]
pub struct NativeV1 {
    pub id: usize,
    pub name: Text,
    pub provider: Text,
    pub group: Option<Text>,
    pub condition: Condition,
}
