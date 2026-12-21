import Proof.Native
import Proof.Transform
import Render
open GateStudy.Policy

#print axioms initial_cap
#print axioms extraction_shrinks
#print axioms deny_preserved
#print axioms normalize_correct
#print axioms slot_agreement
#print axioms compile_block
#print axioms linear_size
#print axioms indexed_compiler

open GateStudy.Spec

#print axioms Path.canonical_of_success
#print axioms Regex.projection_valid
#print axioms Routing.rank_lt
#print axioms Routing.rank_injective
#print axioms Routing.miss_iff
#print axioms Routing.unique
#print axioms Routing.winner_iff
#print axioms Routing.hit_iff
#print axioms Routing.hit_valid
#print axioms IAP.extraction_agrees
#print axioms IAP.narrower_grants
#print axioms IAP.branch_correct
#print axioms IAP.resolve_correct
#print axioms IAP.extracted_tape
#print axioms IAP.wrong_client
#print axioms IAP.denial_preserved
#print axioms IAP.narrowing_preserves_denial
#print axioms IAP.authorization_agrees
#print axioms permit_iff
#print axioms no_fallback
#print axioms permit_mono
#print axioms compose
#print axioms tape_dispatch

#print axioms GateStudy.Native.dispatch_correct
#print axioms GateStudy.Native.named_correct
#print axioms GateStudy.Native.accepted_program
#print axioms GateStudy.Native.decision_correct
#print axioms GateStudy.Native.dispatch_agrees

open GateStudy.Proof.Transform

#print axioms transparent_identity
#print axioms discard_ignores_input
#print axioms ordered_byte_preservation
#print axioms query_confinement
#print axioms query_unique_assignment
#print axioms edited_query_idempotent
#print axioms header_confinement
#print axioms header_removed_absent
#print axioms header_unique_assignment
#print axioms header_origin_no_fabricate
#print axioms header_idempotent
#print axioms retry_equivalence
#print axioms retry_non_idempotent
#print axioms denied_never_transforms
#print axioms non_interference_action
