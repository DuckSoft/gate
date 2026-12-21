import Contract.Parse
import Contract.SiteText
import Contract.TransformText
import Contract.Template
import Contract.Pattern
import Contract.Metadata
import Contract.Predicate
import Contract.Budget
import Contract.Framework
open GateStudy.Contract

#print axioms Metadata.decode_render
#print axioms resolve_total
#print axioms lower_total
#print axioms provider_name
#print axioms access_name
#print axioms access_binding
#print axioms lookup_link
#print axioms forward_gap
#print axioms native_binding
#print axioms linked
#print axioms Budget.necessary
#print axioms Budget.canonical_key
#print axioms Budget.exact_bound
#print axioms Budget.exceeds_gate_limit
#print axioms Budget.exact_location
#print axioms generate_forward
#print axioms generate_oidc
#print axioms generate_dispatch
#print axioms Predicate.print_expr
#print axioms Predicate.execute_emit
#print axioms Literal.literal
#print axioms Literal.decimal
#print axioms Parse.roundtrip
#print axioms SiteText.roundtrip
#print axioms SiteText.decode_roundtrip
#print axioms TransformText.readBoth_roundtrip
#print axioms TransformText.roundtrip
#print axioms TransformText.siteText_preserved
#print axioms Template.groups_nodup
#print axioms Template.groups_lt
#print axioms Template.piece_slots_lt
#print axioms Template.no_dollar_groups
#print axioms Template.refs_lt
#print axioms Template.groups_eq_dedup
#print axioms Pattern.findRunEnd_bounds
#print axioms Pattern.findRunEnd_spec
#print axioms Pattern.compileExpr_region
#print axioms Pattern.compileRaw_wf
#print axioms Pattern.read_groups_nodup
#print axioms Pattern.read_groups_lt
#print axioms Pattern.read_program_eq
#print axioms Predicate.trace_emit
#print axioms Predicate.calls_correct
#print axioms Predicate.generate_total
#print axioms Predicate.named_oidc
#print axioms GateStudy.Contract.combine
#print axioms accepted_iff
#print axioms codegen_iff
#print axioms Framework.policy_pipeline_correct
#print axioms Framework.shorthand_reuses_pipeline
#print axioms Framework.shorthand_monotonic
#print axioms Framework.HostSpec.ofHost_rules
#print axioms Framework.CheckedPass.optional_ok
#print axioms Framework.CheckedPass.required_ok
#print axioms Framework.applyChain_preserves
#print axioms Framework.optimizer_reuses_dispatch
#print axioms Framework.merged_codegen_correct
#print axioms Framework.merged_universal
