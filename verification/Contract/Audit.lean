import Contract.Parse
import Contract.Metadata
import Contract.Predicate
import Contract.Budget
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
#print axioms Predicate.trace_emit
#print axioms Predicate.calls_correct
#print axioms Predicate.generate_total
#print axioms Predicate.named_oidc
#print axioms GateStudy.Contract.combine
#print axioms accepted_iff
#print axioms codegen_iff
