#!/usr/bin/env bash
# Use the tool versions in README.md. Only the standard Aeneas backend
# and production Rust from gate-codegen, src/policy.rs, src/routing/{path,bounds}.rs, and src/proxy/transform.rs enter extraction.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
backend=${AENEAS_LEAN:?Set AENEAS_LEAN to the built Aeneas backends/lean directory}
imports=$(cd "$backend" && lake env printenv LEAN_PATH)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
cp "$root/gate-codegen/src/policy/"{input,resolved,resolve,emitter}.rs .
mkdir selectors Router Generator
cp "$root/gate-codegen/src/"{source,plans}.rs .
cp "$root/gate-codegen/src/selectors.rs" .
cp "$root/gate-codegen/src/selectors/"{ranges,native}.rs selectors/
printf '%s\n' 'pub mod state;' 'pub mod selectors;' >router.rs
printf '%s\n' 'pub mod input;' 'pub mod resolved;' 'pub mod resolve;' 'pub mod emitter;' 'pub mod source;' 'pub mod plans;' > generator.rs
cp "$root/gate-codegen/src/tagged/emit/table/cells.rs" .
cp "$root/gate-codegen/src/tagged/"{moves,live,interval,walk}.rs .
cp "$root/gate-codegen/src/tagged/moves/"{render,seed,graph,native,packed}.rs .
cp "$root/gate-codegen/src/"{simulation,priority,pruning,closure,state,thompson,interpolate,regex_ir}.rs .
cp "$root/src/routing/"{path,bounds}.rs .
cp "$root/src/proxy/transform.rs" .
extract() {
  local name=$1 entry
  shift
  local -a roots=()
  for entry in "$@"; do roots+=(--start-from "crate::$entry"); done
  charon rustc --preset aeneas --sysroot default "${roots[@]}" --dest-file "$name.llbc" \
    -- --edition=2021 --crate-type=lib -Adead-code "$name.rs"
  aeneas -backend lean -loops-to-rec -use-lean-modules false -no-progress-bar -dest . "$name.llbc"
}
charon rustc --preset aeneas --sysroot default --dest-file generator.llbc \
  --start-from crate::resolve::all --start-from crate::emitter::module --start-from crate::plans::write --start-from crate::plans::any_groups \
  -- --edition=2021 --crate-type=lib -Adead-code generator.rs
aeneas -backend lean -loops-to-rec -use-lean-modules false \
  -split-files -no-progress-bar -dest Generator generator.llbc
cp "$root/verification/aeneas/Generator/FunsExternal.lean" Generator/
charon rustc --preset aeneas --sysroot default --dest-file router.llbc \
  --start-from crate::selectors::stream --start-from crate::selectors::append --start-from crate::selectors::finish \
  --start-from crate::selectors::native::groups --start-from crate::selectors::native::transition --start-from crate::selectors::ranges::lower --start-from crate::selectors::ranges::check_groups --start-from crate::state::table \
  -- --edition=2021 --crate-type=lib -Adead-code router.rs
aeneas -backend lean -loops-to-rec -namespace GateStudy -use-lean-modules false \
  -split-files -no-progress-bar -dest Router router.llbc
cp "$root/verification/aeneas/Router/"{TypesExternal,FunsExternal}.lean Router/
extract moves lower projection rename initial_layout finish_projection old seed::prepare identity render::assignment render::finish graph::check graph::check_projection graph::is_terminal graph::max_count graph::check_partition native::write packed::cell packed::result packed::dispatch
extract simulation check
extract priority winner key contains_sorted check_sorted_set check_rank_order
extract closure closure targets next_epoch bit literal_edges class_mask new_node insert transitions check_roles check_classes
extract pruning dominator keep summarize retain label
extract thompson repeat sequence alternatives
extract cells pack unpack verify check_row check_addresses
extract live propagate seek index check_live
extract interval restrict route_end dense
extract interpolate parse
extract regex_ir compile_program is_always_start_anchored
extract path canon_bytes
extract bounds check_spans check_route_id check_group_slot
extract transform classify_header valid_header_value valid_header_prefix validate_credential_len percent_encode_component retain_query checked_target_len assemble_target
# Supply the real Claims trait to include! for type checking. Only the
# Snapshot methods, independent of the arms, are used by ReaderProof.
cp -r "$root/gate-codegen/src/policy" policy
rustc --edition=2021 -Adead-code -Aunused-imports -o interface - <<'RS'
mod policy;
mod source;
fn main() {
    print!("{}", policy::generate(&[], &[], &[]).unwrap());
}
RS
./interface > policies.rs
cp "$root/src/policy.rs" reader.rs
OUT_DIR="$scratch" charon rustc --preset aeneas --sysroot default --dest-file reader.llbc   -- --edition=2021 --crate-type=lib -Adead-code reader.rs
charon rustc --preset aeneas --sysroot default --start-from 'crate::walk' --dest-file walk.llbc \
  -- --edition=2021 --crate-type=lib -Adead-code walk.rs
mkdir Reader Walk
aeneas -backend lean -loops-to-rec -use-lean-modules false -split-files -no-progress-bar -dest Walk walk.llbc
cp "$root/verification/aeneas/Walk/FunsExternal.lean" Walk/
aeneas -backend lean -loops-to-rec -use-lean-modules false -split-files   -no-progress-bar -dest Reader reader.llbc
cp "$root/verification/aeneas/Reader/FunsExternal.lean" Reader/
if grep -En '(^|[^[:alnum:]_])(sorry|axiom|admit|opaque)([^[:alnum:]_]|$)' \
    ./*.lean Router/TypesExternal.lean {Reader,Walk,Router,Generator}/{Types,Funs,FunsExternal}.lean; then
  echo 'Incomplete translation of an emitter' >&2
  exit 1
fi
export LEAN_PATH="$scratch:$imports"
mkdir Spec Proof Contract TDFA Shared IAP Frontend Tagged Plain Emit Compose
cp "$root/verification/aeneas/Loops.lean" .
for module in Policy Refinement Spec/Path Spec/Claims Spec/Captures Spec/Routing \
    Spec/IAP Spec/Dispatch Spec/Transform Native Render Proof/Composition Proof/Native Proof/Transform TDFA/Machine \
    TDFA/Ordered TDFA/Language TDFA/Recognize TDFA/Search TDFA/Symbolic TDFA/Bank TDFA/Selection \
    TDFA/Certificate TDFA/Dispatch TDFA/Tracking TDFA/Materialize TDFA/Pairing TDFA/Fragment TDFA/Thompson TDFA/Predicate TDFA/Wiring TDFA/Batch TDFA/Repeat TDFA/Stack TDFA/Anchor TDFA/Inspect TDFA/Layout \
    Contract/Input Contract/Rust Contract/Link Contract/Compiler Contract/Metadata Contract/Predicate \
    Contract/Literal Contract/Parse Contract/SiteText Contract/TransformText Contract/Template Contract/Pattern Contract/Framework; do
  cp "$root/verification/$module.lean" "$module.lean"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
# Extracted crates and Shared/Writer (needed by Reader/FunsExternal).
cp "$root/verification/aeneas/Shared/Writer.lean" Shared/Writer.lean
for module in Loops Generator/Types Generator/FunsExternal Generator/Funs Router/TypesExternal Router/Types Router/FunsExternal Router/Funs Shared/Writer \
    Reader/Types Reader/FunsExternal Reader/Funs Walk/Types Walk/FunsExternal Walk/Funs Moves Simulation Priority Pruning Closure Thompson Cells Live Interval Interpolate RegexIr Path Bounds Transform; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
# Compile proofs strictly layer-by-layer (each file is copied only when reached,
# so Lean enforces the 7-layer acyclic DAG: Shared -> IAP -> Frontend -> Tagged -> Plain -> Emit -> Compose).
compile_layer() {
  local module
  for module in "$@"; do
    cp "$root/verification/aeneas/$module.lean" "$module.lean"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee -a audit
  done
}
# Layer 0 · Shared (Writer compiled above)
compile_layer \
  Shared/PlanProof Shared/PlanGroups Shared/PlanText Shared/TemplateProof Shared/ModuleProof \
  Shared/WalkVec Shared/SimulationProof Shared/RangeProof Shared/ArrayProof \
  Shared/PathProof Shared/BoundsProof Shared/TransformProof
# Layer 1 · IAP (policy resolver, emitter, runtime reader)
compile_layer \
  IAP/Lookup IAP/Expression IAP/Dispatch IAP/Marshal \
  IAP/EmitterProof IAP/ReaderProof IAP/Arguments IAP/Invoke IAP/Runtime
# Layer 2 · Frontend (NFA/Thompson, closure, priority, pruning, DFA, liveness boundary)
compile_layer \
  Frontend/PriorityProof Frontend/RankProof Frontend/KeyProof Frontend/ClosureProof \
  Frontend/EpochProof Frontend/PruningProof Frontend/ActivityProof Frontend/OwnerProof \
  Frontend/SubsetProof Frontend/TableProof Frontend/ClassesProof Frontend/RepresentativeProof \
  Frontend/RowProof Frontend/InternProof Frontend/TrieProof Frontend/BitProof \
  Frontend/MaskProof Frontend/RepeatProof Frontend/NetworkProof Frontend/EdgeProof \
  Frontend/AllocationProof Frontend/MarkProof Frontend/NumberedProof Frontend/AlgebraProof \
  Frontend/EmissionProof Frontend/SequenceProof Frontend/PrefixProof Frontend/LiteralProof \
  Frontend/IndexProof Frontend/PatternProof Frontend/BasisProof Frontend/LanguageProof \
  Frontend/HostProof Frontend/PatternPairing Frontend/PatternRecognize Frontend/LoweringProof \
  Frontend/TerminalProof Frontend/RoleProof Frontend/RouteProof \
  Frontend/DfaProof Frontend/PlainProof Frontend/LiveProof Frontend/ReverseProof \
  Frontend/LiveSetProof Frontend/DriverCheckProof
# Layer 3 · Tagged (walk, register reuse, move lowering, reduction, packed & native tables)
compile_layer \
  Tagged/WalkModel Tagged/WalkProof Tagged/WalkFan Tagged/WalkBytes Tagged/WalkLink \
  Tagged/GroupSlots Tagged/WalkProgram Tagged/WalkSets Tagged/MovesProof Tagged/SlotsProof \
  Tagged/WalkMap Tagged/SeedProof Tagged/WalkClosure Tagged/ProjectionProof \
  Tagged/GraphModel Tagged/IntervalProof Tagged/DenseProof Tagged/ReuseProof Tagged/ProgramTracker Tagged/LiveOrderProof \
  Tagged/LiveTrackProof Tagged/TaggedProof Tagged/ReductionProof Tagged/IdentityProof \
  Tagged/RenderProof Tagged/HandoffProof Tagged/PackedProof Tagged/ArmsProof \
  Tagged/GroupProof Tagged/CellsProof Tagged/Readback Tagged/PackedRows \
  Tagged/NativeProof Tagged/HostCheckProof Tagged/CellArrayProof Tagged/WidthProof Tagged/DispatchProof
# Layer 4 · Plain (capture-free automaton layout, scanning, placement)
compile_layer \
  Plain/PlainEmitProof Plain/PlainLayoutProof Plain/ColumnsProof Plain/PlainArrayProof \
  Plain/StateProof Plain/TargetProof Plain/RowCells Plain/ColumnProof Plain/ClassScan \
  Plain/PlacementProof Plain/SelectIds
# Layer 5 · Emit (Rust source printers, lex/parse roundtrips, register machine, graph check)
compile_layer \
  Emit/TableText Emit/SourceProof Emit/PieceProof Emit/LexProof Emit/TreeProof \
  Emit/LoopProof Emit/OperandProof Emit/AssignProof Emit/ByteText Emit/DispatchText \
  Emit/PackedText Emit/BranchProof Emit/RegisterProof Emit/FiniteProof Emit/DecisionProof \
  Emit/TableOnly Emit/CellLayout Emit/Driver Emit/Direct Emit/PlainText Emit/BindProof \
  Emit/PrepareProof Emit/TransferProof Emit/BucketProof Emit/CollectProof Emit/OuterProof \
  Emit/TagHead Emit/TagTree Emit/TagText Emit/GraphProof Emit/GraphInput Emit/FrameProof \
  Emit/TagCalls Emit/PackedWriter Emit/TagDriver
# Layer 6 · Compose (end-to-end host, module, stream, reader, and universal producer theorems)
compile_layer \
  Compose/LinkProof Compose/SelectorText Compose/BodyText Compose/ModuleText \
  Compose/FilesProof Compose/StreamProof Compose/StreamLink Compose/ReaderIds \
  Compose/ReaderDecision Compose/SessionInput Compose/Producer Compose/MachineRequest \
  Compose/DaemonBoundary Compose/TransformBoundary
grep -Fq "'GateStudy.PlanProof.borrowed' " audit
grep -Fq "'GateStudy.PlanProof.emitted' " audit
grep -Fq "'GateStudy.MachineRequest.same' " audit
grep -Fq "'GateStudy.MachineRequest.requests' " audit
grep -Fq "'GateStudy.MachineRequest.siteRequests' " audit
grep -Fq "'GateStudy.MachineRequest.fullRequests' " audit
grep -Fq "'GateStudy.Producer.fullSource' " audit
grep -Fq "'GateStudy.Producer.fullRequests' " audit
grep -Fq "'GateStudy.Producer.fullUniversal' " audit
grep -Fq "'GateStudy.LanguageProof.patternDirect' " audit
for name in compile_paired_zero compile_paired_pos compile_paired compile_numbered compile_anchored; do
  grep -Fq "'GateStudy.PatternPairing.$name' " audit
done
for name in accepts_u128OfNat compileExpr_reach compile_recognizes compile_main; do
  grep -Fq "'GateStudy.PatternRecognize.$name' " audit
done
for name in is_always_start_anchored_correct compile_expr_correct compile_program_correct extracted_paired extracted_anchored extracted_recognizes extracted_main; do
  grep -Fq "'GateStudy.LoweringProof.$name' " audit
done
for name in build_code ofExtracted byte_bounds byte_tested_before byte_tested_restrict; do
  grep -Fq "'GateStudy.ProgramTracker.$name' " audit
done
for name in PlanGroups.test PlanGroups.active PlanGroups.empty LiveSetProof.Plain.aligned SelectorText.plans SelectorText.generated; do
  grep -Fq "'GateStudy.$name' " audit
done
grep -Fq "'GateStudy.PlanText.roundtrip' " audit
grep -Fq "'GateStudy.PlanText.closed' " audit
for name in parse_correct parse_groups_nodup parse_groups_lt parse_groups_dedup; do
  grep -Fq "'GateStudy.TemplateProof.$name' " audit
done
for name in literal_correct find_client_correct find_claim_correct resolve_expr_correct emit_expr_correct \
    resolve_all_correct emit_module_correct module_correct policy_module \
    accepted_source accepted_bytes accepted_calls named_claims iap_correct request; do
  grep -Fq "'GateStudy.EmitterProof.$name' " audit
done
for name in subject contains invoke_all; do
  grep -Fq "'GateStudy.ReaderProof.$name' " audit
done
grep -Fq "'GateStudy.WalkProof.correct' " audit
grep -Fq "'GateStudy.WalkFan.expand' " audit
grep -Fq "'GateStudy.WalkLink.simulate' " audit
grep -Fq "'GateStudy.WalkBytes.lookup' " audit
grep -Fq "'GateStudy.WalkProgram.Tracker.local_step' " audit
grep -Fq "'GateStudy.GroupSlots.parse' " audit
grep -Fq "'GateStudy.GroupSlots.scan_eq_dedup' " audit
grep -Fq "'GateStudy.GroupSlots.from_parse' " audit
grep -Fq "'GateStudy.GroupSlots.Build.exactIndex' " audit
grep -Fq "'GateStudy.GroupSlots.Build.bound' " audit
grep -Fq "'GateStudy.WalkMap.decode_run' " audit
grep -Fq "'GateStudy.WalkSets.Adapter.callbacks' " audit
grep -Fq "'GateStudy.SeedProof.Input.correct' " audit
grep -Fq "'GateStudy.WalkClosure.exact_output' " audit
for name in lower_correct every_path; do
  grep -Fq "'GateStudy.MovesProof.$name' " audit
done
grep -Fq "'GateStudy.SlotsProof.old_correct' " audit
for name in rename_correct initial_layout_correct finish_projection_correct projection_correct finish_correct; do
  grep -Fq "'GateStudy.ProjectionProof.$name' " audit
done
for name in check_sound all_paths canonical; do
  grep -Fq "'GateStudy.ControlProof.$name' " audit
done
for name in finish_iff step_eq accepts; do
  grep -Fq "'GateStudy.BasisProof.$name' " audit
done
for name in stable has count unique; do
  grep -Fq "'GateStudy.ColumnsProof.$name' " audit
done
for name in represented ArrayData.inside ArrayData.eof ArrayData.stored Emission.compiled; do
  grep -Fq "'GateStudy.PlainArrayProof.$name' " audit
done
for name in covers indices ordered; do
  grep -Fq "'GateStudy.RankProof.$name' " audit
done
for name in scan_correct winner_correct; do
  grep -Fq "'GateStudy.PriorityProof.$name' " audit
done
grep -Fq "'GateStudy.ClosureProof.closure_correct' " audit
grep -Fq "'GateStudy.ClosureProof.transition_correct' " audit
for name in advance bounded Prepared.fresh; do
  grep -Fq "'GateStudy.EpochProof.$name' " audit
done
grep -Fq "'GateStudy.TableProof.walk' " audit
for name in covered extracted bound same fixed; do
  grep -Fq "'GateStudy.ClassesProof.$name' " audit
done
for name in valid resolve Construction.walk; do
  grep -Fq "'GateStudy.InternProof.$name' " audit
done
for name in summary_correct retain_correct; do
  grep -Fq "'GateStudy.ActivityProof.$name' " audit
done
for name in class_move reachable eof CloseRun.exact_image; do
  grep -Fq "'GateStudy.SubsetProof.$name' " audit
done
grep -Fq "'GateStudy.RangeProof.ranges_correct' " audit
grep -Fq "'GateStudy.RangeProof.roundtrip' " audit
grep -Fq "'GateStudy.ArrayProof.roundtrip' " audit
grep -Fq "'GateStudy.StateProof.word' " audit
grep -Fq "'GateStudy.StateProof.stopped' " audit
grep -Fq "'GateStudy.TargetProof.targets' " audit
grep -Fq "'GateStudy.RowCells.cells' " audit
grep -Fq "'GateStudy.ClassScan.columns' " audit
grep -Fq "'GateStudy.TableText.roundtrip' " audit
grep -Fq "'GateStudy.SourceProof.simulate' " audit
grep -Fq "'GateStudy.PieceProof.fixed' " audit
grep -Fq "'GateStudy.PieceProof.arm' " audit
grep -Fq "'GateStudy.LexProof.head_ok' " audit
grep -Fq "'GateStudy.LexProof.keys_ok' " audit
grep -Fq "'GateStudy.LexProof.fallback_ok' " audit
grep -Fq "'GateStudy.TreeProof.parsed' " audit
grep -Fq "'GateStudy.LoopProof.parsed' " audit
grep -Fq "'GateStudy.TableOnly.built' " audit
grep -Fq "'GateStudy.TableOnly.selection' " audit
grep -Fq "'GateStudy.CellLayout.packed' " audit
grep -Fq "'GateStudy.SelectIds.selected' " audit
grep -Fq "'GateStudy.Driver.table' " audit
grep -Fq "'GateStudy.Direct.built' " audit
grep -Fq "'GateStudy.PlainLayoutProof.Visit.entry' " audit
grep -Fq "'GateStudy.Direct.selection' " audit
grep -Fq "'GateStudy.PlainText.directBuilt' " audit
grep -Fq "'GateStudy.PlainText.prefixOfDriver' " audit
grep -Fq "'GateStudy.PlainText.nativeBuilt' " audit
grep -Fq "'GateStudy.BindProof.labels' " audit
grep -Fq "'GateStudy.BindProof.built' " audit
grep -Fq "'GateStudy.PrepareProof.prepare' " audit
grep -Fq "'GateStudy.PrepareProof.handoff' " audit
grep -Fq "'GateStudy.PrepareProof.built' " audit
grep -Fq "'GateStudy.TransferProof.transition_correct' " audit
grep -Fq "'GateStudy.BucketProof.grouped' " audit
grep -Fq "'GateStudy.CollectProof.grouping' " audit
grep -Fq "'GateStudy.OuterProof.cases_correct' " audit
grep -Fq "'GateStudy.OuterProof.built' " audit
grep -Fq "'GateStudy.OuterProof.selection' " audit
grep -Fq "'GateStudy.OperandProof.operand_ok' " audit
grep -Fq "'GateStudy.OperandProof.emitted' " audit
grep -Fq "'GateStudy.AssignProof.executed' " audit
grep -Fq "'GateStudy.ByteText.byte' " audit
grep -Fq "'GateStudy.ByteText.roundtrip' " audit
grep -Fq "'GateStudy.DispatchText.commands_ok' " audit
grep -Fq "'GateStudy.DispatchText.answers_ok' " audit
grep -Fq "'GateStudy.PackedText.roundtrip' " audit
grep -Fq "'GateStudy.BranchProof.simulate' " audit
grep -Fq "'GateStudy.TagHead.roundtrip' " audit
grep -Fq "'GateStudy.TagTree.parsed' " audit
grep -Fq "'GateStudy.TagText.roundtrip' " audit
grep -Fq "'GateStudy.KeyProof.correct' " audit
grep -Fq "'GateStudy.KeyProof.order' " audit
grep -Fq "'GateStudy.Contract.host_rules' " audit
grep -Fq "'GateStudy.Contract.SiteText.roundtrip' " audit
grep -Fq "'GateStudy.Contract.SiteText.decode_roundtrip' " audit
grep -Fq "'GateStudy.Producer.output' " audit
grep -Fq "'GateStudy.Producer.trace' " audit
grep -Fq "'GateStudy.Producer.lowering' " audit
grep -Fq "'GateStudy.Producer.source' " audit
grep -Fq "'GateStudy.Producer.compiler' " audit
grep -Fq "'GateStudy.Producer.requests' " audit
grep -Fq "'GateStudy.Producer.universal' " audit
grep -Fq "'GateStudy.Producer.SiteLocal.toLocal' " audit
grep -Fq "'GateStudy.Producer.siteSource' " audit
grep -Fq "'GateStudy.Producer.siteRequests' " audit
grep -Fq "'GateStudy.Producer.siteUniversal' " audit
grep -Fq "'GateStudy.ReaderIds.index' " audit
grep -Fq "'GateStudy.ReaderIds.native' " audit
grep -Fq "'GateStudy.ReaderDecision.policy' " audit
grep -Fq "'GateStudy.ReaderDecision.access' " audit
grep -Fq "'GateStudy.ReaderDecision.request' " audit
grep -Fq "'GateStudy.ReaderDecision.compiler' " audit
grep -Fq "'GateStudy.SessionInput.same' " audit
grep -Fq "'GateStudy.SessionInput.matchesInput' " audit
grep -Fq "'GateStudy.SessionInput.compiler' " audit
grep -Fq "'GateStudy.Arguments.expression' " audit
grep -Fq "'GateStudy.Arguments.tokens' " audit
grep -Fq "'GateStudy.Arguments.generated' " audit
grep -Fq "'GateStudy.Invoke.recover' " audit
grep -Fq "'GateStudy.Invoke.read' " audit
grep -Fq "'GateStudy.Runtime.tokens' " audit
grep -Fq "'GateStudy.Runtime.dispatch' " audit
grep -Fq "'GateStudy.Runtime.accepted' " audit
grep -Fq "'GateStudy.Runtime.claims' " audit
grep -Fq "'GateStudy.Readback.column' " audit
grep -Fq "'GateStudy.Readback.row' " audit
grep -Fq "'GateStudy.PackedRows.cell' " audit
grep -Fq "'GateStudy.PackedRows.dispatch' " audit
grep -Fq "'GateStudy.PackedRows.eof' " audit
grep -Fq "'GateStudy.PackedRows.byte' " audit
grep -Fq "'GateStudy.PackedRows.packing' " audit
grep -Fq "'GateStudy.StreamProof.stream_loop' " audit
grep -Fq "'GateStudy.StreamProof.stream' " audit
grep -Fq "'GateStudy.StreamLink.traces' " audit
grep -Fq "'GateStudy.StreamLink.lowering' " audit
grep -Fq "'GateStudy.FilesProof.linked' " audit
grep -Fq "'GateStudy.FilesProof.correct' " audit
grep -Fq "'GateStudy.FilesProof.domain' " audit
grep -Fq "'GateStudy.FilesProof.source' " audit
grep -Fq "'GateStudy.FilesProof.compiler' " audit
grep -Fq "'GateStudy.PlanText.framed' " audit
grep -Fq "'GateStudy.ModuleText.slots_ok' " audit
grep -Fq "'GateStudy.ModuleText.defs_ok' " audit
grep -Fq "'GateStudy.ModuleText.roundtrip' " audit
grep -Fq "'GateStudy.PlainText.loop_rest' " audit
grep -Fq "'GateStudy.PlainText.direct_rest' " audit
grep -Fq "'GateStudy.TagText.rest' " audit
grep -Fq "'GateStudy.BodyText.framed' " audit
grep -Fq "'GateStudy.SelectorText.built' " audit
grep -Fq "'GateStudy.SelectorText.capacity' " audit
grep -Fq "'GateStudy.GraphProof.checked' " audit
grep -Fq "'GateStudy.GraphProof.validated' " audit
grep -Fq "'GateStudy.GraphProof.Check.valid' " audit
for name in programs sizes Checked.valid; do
  grep -Fq "'GateStudy.GraphInput.$name' " audit
done
grep -Fq "'GateStudy.FrameProof.emitted' " audit
grep -Fq "'GateStudy.FrameProof.exactText' " audit
grep -Fq "'GateStudy.TagCalls.transfer' " audit
grep -Fq "'GateStudy.TagCalls.block' " audit
grep -Fq "'GateStudy.TagDriver.sequence' " audit
grep -Fq "'GateStudy.TagDriver.start' " audit
grep -Fq "'GateStudy.TagDriver.emitted' " audit
grep -Fq "'GateStudy.PackedWriter.cell' " audit
grep -Fq "'GateStudy.PackedWriter.result' " audit
grep -Fq "'GateStudy.PackedWriter.dispatch' " audit
grep -Fq "'GateStudy.PackedWriter.operations' " audit
grep -Fq "'GateStudy.PackedWriter.exits' " audit
grep -Fq "'GateStudy.PackedWriter.classes' " audit
grep -Fq "'GateStudy.PackedWriter.emitted' " audit
grep -Fq "'GateStudy.SelectorText.selection' " audit
grep -Fq "'GateStudy.SelectorText.compiler' " audit
grep -Fq "'GateStudy.RegisterProof.command' " audit
grep -Fq "'GateStudy.RegisterProof.packed' " audit
grep -Fq "'GateStudy.RegisterProof.branch' " audit
grep -Fq "'GateStudy.FiniteProof.assign_ok' " audit
grep -Fq "'GateStudy.FiniteProof.table_ok' " audit
grep -Fq "'GateStudy.FiniteProof.run_ok' " audit
grep -Fq "'GateStudy.FiniteProof.cursor' " audit
grep -Fq "'GateStudy.FiniteProof.execute_ok' " audit
grep -Fq "'GateStudy.FiniteProof.usize' " audit
grep -Fq "'GateStudy.FiniteProof.selection' " audit
grep -Fq "'GateStudy.CellLayout.selection' " audit
for name in dominator_correct invariant pruned_winner; do
  grep -Fq "'GateStudy.PruningProof.$name' " audit
done
for name in recorded Layout.endpoints; do
  grep -Fq "'GateStudy.OwnerProof.$name' " audit
done
grep -Fq "'GateStudy.MaskProof.class_mask' " audit
grep -Fq "'GateStudy.RepeatProof.emitted' " audit
grep -Fq "'GateStudy.RepeatProof.correct' " audit
grep -Fq "'GateStudy.NetworkProof.accepts' " audit
grep -Fq "'GateStudy.ModuleProof.exact_source' " audit
grep -Fq "'GateStudy.ModuleProof.exported' " audit
grep -Fq "'GateStudy.LinkProof.linked' " audit
grep -Fq "'GateStudy.LinkProof.compiler' " audit
grep -Fq "'GateStudy.RepresentativeProof.slot' " audit
for name in trace Row.copied Row.used; do
  grep -Fq "'GateStudy.RowProof.$name' " audit
done
grep -Fq "'GateStudy.MarkProof.alloc' " audit
grep -Fq "'GateStudy.MarkProof.add' " audit
grep -Fq "'GateStudy.MarkProof.Rows.build' " audit
for name in fresh insert layout; do
  grep -Fq "'GateStudy.AllocationProof.$name' " audit
done
grep -Fq "'GateStudy.EdgeProof.recognize' " audit
grep -Fq "'GateStudy.NumberedProof.recognizes' " audit
grep -Fq "'GateStudy.AlgebraProof.accepts' " audit
grep -Fq "'GateStudy.SequenceProof.sequence' " audit
grep -Fq "'GateStudy.SequenceProof.alternatives' " audit
for name in regular trie terminal; do
  grep -Fq "'GateStudy.IndexProof.$name' " audit
done
grep -Fq "'GateStudy.HostProof.host' " audit
grep -Fq "'GateStudy.RoleProof.edges' " audit
grep -Fq "'GateStudy.TerminalProof.rows' " audit
grep -Fq "'GateStudy.TerminalProof.terminal' " audit
grep -Fq "'GateStudy.RouteProof.Construction.input' " audit
grep -Fq "'GateStudy.RouteProof.Frontend.assemble' " audit
grep -Fq "'GateStudy.PrefixProof.Exclusion.finish' " audit
grep -Fq "'GateStudy.PrefixProof.exclusion' " audit
grep -Fq "'GateStudy.LanguageProof.pattern' " audit
for name in root Built.trie Emit.wiring Built.add Built.pattern; do
  grep -Fq "'GateStudy.EmissionProof.$name' " audit
done
for name in bit select singleton all; do
  grep -Fq "'GateStudy.BitProof.$name' " audit
done
for name in Built.trie Terminal.literal; do
  grep -Fq "'GateStudy.LiteralProof.$name' " audit
done
for name in Trie.present Literal.finish segment Marker.finish; do
  grep -Fq "'GateStudy.TrieProof.$name' " audit
done
grep -Fq "'GateStudy.PatternProof.accepts' " audit
grep -Fq "'GateStudy.LanguageProof.eligible_iff' " audit
for name in Boundary.raw selection request; do
  grep -Fq "'GateStudy.RouteProof.$name' " audit
done
for name in raw_answers checked minimized projected selection request; do
  grep -Fq "'GateStudy.DfaProof.$name' " audit
done
for name in materialized from_subset Build.select request; do
  grep -Fq "'GateStudy.TaggedProof.$name' " audit
done
for name in Project.preserves check_projection_sound check_projection_preserves quotient row_quotient_preserves projectionPass quotientPass Reduces.preserves selection request; do
  grep -Fq "'GateStudy.ReductionProof.$name' " audit
done
for name in identity_correct early enter; do
  grep -Fq "'GateStudy.IdentityProof.$name' " audit
done
for name in assignment finish tuple_correct rendered_transfer; do
  grep -Fq "'GateStudy.RenderProof.$name' " audit
done
for name in transfer_correct emitted follows selection; do
  grep -Fq "'GateStudy.HandoffProof.$name' " audit
done
for name in roundtrip read_cell suffix table_selection; do
  grep -Fq "'GateStudy.PackedProof.$name' " audit
done
for name in cover advance preserves entry; do
  grep -Fq "'GateStudy.DispatchProof.$name' " audit
done
for name in plain_entry tagged_entry; do
  grep -Fq "'GateStudy.PlacementProof.$name' " audit
done
for name in push Grouped.correct Grouped.choose_correct; do
  grep -Fq "'GateStudy.GroupProof.$name' " audit
done
for name in disjoint Mixed.choice mixed selection; do
  grep -Fq "'GateStudy.NativeProof.$name' " audit
done
for name in pack unpack roundtrip; do
  grep -Fq "'GateStudy.CellsProof.$name' " audit
done
for name in stored index; do
  grep -Fq "'GateStudy.CellArrayProof.$name' " audit
done
for name in fits read; do
  grep -Fq "'GateStudy.WidthProof.$name' " audit
done
for name in needed selection partitioned; do
  grep -Fq "'GateStudy.PlainProof.$name' " audit
done
for name in advance follow selection; do
  grep -Fq "'GateStudy.PlainEmitProof.$name' " audit
done
for name in selection access dispatch_correct correct compiler; do
  grep -Fq "'GateStudy.DecisionProof.$name' " audit
done
for name in capacity layout; do
  grep -Fq "'GateStudy.PlainLayoutProof.$name' " audit
done
grep -Fq "'GateStudy.LiveProof.propagate' " audit
for name in index coverage graphic; do
  grep -Fq "'GateStudy.ReverseProof.$name' " audit
done
for name in Schedule.calls Schedule.seed seeds; do
  grep -Fq "'GateStudy.LiveSetProof.$name' " audit
done
for name in order ordered seek align; do
  grep -Fq "'GateStudy.LiveOrderProof.$name' " audit
done
for name in at_finish before_step cursor tracker Analysis.labelled; do
  grep -Fq "'GateStudy.LiveTrackProof.$name' " audit
done
for name in members noTags Plain.info; do
  grep -Fq "'GateStudy.LiveSetProof.$name' " audit
done
for name in restrict sparse route_end; do
  grep -Fq "'GateStudy.IntervalProof.$name' " audit
done
for name in longest abort; do
  grep -Fq "'GateStudy.DenseProof.$name' " audit
done
for name in partition constant reuse Shared.same; do
  grep -Fq "'GateStudy.ReuseProof.$name' " audit
done
for name in is_strictly_ascending_sound contains_sorted_true contains_sorted_iff \
    check_sorted_set_perm check_rank_order_sorted check_roles_edges \
    check_classes_sound check_classes_move live_strictly_ascending_sound \
    live_contains_sorted_sound live_subset_sorted_sublist check_live_sound check_live_no_tags; do
  grep -Fq "'GateStudy.DriverCheckProof.$name' " audit
done
for name in aligned_of_sublist checked_live_at_finish checked_live_before_step \
    checked_live_cursor is_terminal_sound max_count_sound check_partition_layout \
    check_row_sound check_addresses_sound check_groups_choose; do
  grep -Fq "'GateStudy.HostCheckProof.$name' " audit
done
for name in canon_bytes_eq canon_bytes_canonical; do
  grep -Fq "'GateStudy.PathProof.$name' " audit
done
for name in check_spans_iff check_spans_valid check_route_id_iff check_group_slot_iff; do
  grep -Fq "'GateStudy.BoundsProof.$name' " audit
done
for name in classify_header_eq valid_header_value_eq valid_header_prefix_eq validate_credential_len_eq \
    percent_encode_component_eq retain_query_eq checked_target_len_iff assemble_target_eq; do
  grep -Fq "'GateStudy.TransformProof.$name' " audit
done
for name in request_with_extracted_path selector_guards compiled_program; do
  grep -Fq "'GateStudy.DaemonBoundary.$name' " audit
done
for name in toSelection_of_spec pool_creds_isolated suffix_prepared_eq \
    edited_mode2_target_eq edited_mode3_target_eq proxy_step_eq \
    denied_never_transforms routing_auth_non_interference daemon_transform_sound; do
  grep -Fq "'GateStudy.TransformBoundary.$name' " audit
done
grep -Fq "'GateStudy.Contract.Metadata.decode_render' " audit
if grep -Ev 'depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]$|does not depend on any axioms$' audit; then
  exit 1
fi
