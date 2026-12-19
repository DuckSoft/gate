use crate::model::*;
#[allow(dead_code)]
pub static POLICY_INPUTS: &[crate::policy_input::NativeV1] = &[];
pub static SITE: Site = Site {
    access_log: true,
    listeners: &[],
    hosts: &[],
    pools: &[],
    providers: &[],
    policies: &[],
    networks: &[],
};
