use crate::model::*;
#[allow(unused_imports)]
use crate::policy_input::{Condition, Expr, NativeV1};
#[allow(dead_code)]
const ROUTE_POLICIES: &[&[Option<PolicyId>]] = &[];
#[allow(dead_code)]
const POLICY_PROVIDERS: &[Option<ProviderId>] = &[];
#[allow(dead_code)]
const PROVIDER_SCHEMAS: &[ProviderSchema] = &[];
#[allow(dead_code)]
const ROUTE_REWRITES: &[&[Option<ProxyRoutePlan>]] = &[];
#[allow(dead_code)]
pub static POLICY_INPUTS: &[NativeV1] = &[];
pub static SITE: Site = Site {
    access_log: true,
    listeners: &[],
    hosts: &[],
    pools: &[],
    providers: &[],
    policies: &[],
    networks: &[],
};
