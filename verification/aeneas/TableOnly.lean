import TableText
import DecisionProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.DecisionProof
open GateStudy.PlainEmitProof GateStudy.PlainArrayProof GateStudy.TableText
namespace GateStudy.TableOnly

/-- A table entry delegates the whole path. No native block or dispatcher
    entry is reachable. The placeholder fields are never observed. -/
def base : Program where
  entry := .table 0
  answer _ := none
  block _ := ⟨[],.done none,.skip⟩
  classes := []
  data := []
  tag := 0
  width := 0

def idle : DispatchProof.Schedule Instruction where
  placement := ⟨fun _ => false,fun _ _ => false,by simp⟩
  issued _ := false

theorem complete (a : Program) (entry : a.entry = .table 0) :
    DispatchProof.Complete (PlacementProof.plain a) idle := by
  have h := DispatchProof.History.root (e := PlacementProof.plain a) (p := idle.placement) false
    (by simp [PlacementProof.plain,entry])
  simpa [DispatchProof.Complete,idle] using h

def opening := "fn plain(path:&[u8])->Option<RouteId>{ "
def closing := "table(path, 0)\n }\nplain(path).map(|id| (id,Spans::new(&[])))"

/-- Read the entire function body. Only the text is available here.
    The previous call to the Rust writer and the plan are unavailable. -/
def parseBody (body : String) : Option Program := do
  let s ← eat opening body.toList
  let (a,s) ← load base s
  if s = closing.toList then some a else none

def read (body : String) : Option Selector :=
  (parseBody body).map fun a => .plain a idle

structure Input where
  keys : Slice U8
  cells : Slice Usize
  width : Usize
  count : Usize
  length : keys.val.length = 256
  size : count.val = cells.val.length

def Input.program (i : Input) : Program :=
  { base with
    classes := i.keys.val.map (fun b => UInt8.ofNat b.val)
    data := i.cells.val.map UScalar.val
    width := i.width.val
    tag := PlainLayoutProof.tag i.cells.val.length }

/-- The driver appends the entry call at offset zero when the initial
    state is in the table. Both Rust writing steps are extracted. -/
structure Wrote (i : Input) (h : ModuleProof.Host) : Prop where
  calls : ∃ tag text, selectors.table_tag i.count = .ok tag ∧
    selectors.plain_table ModuleProof.buffer "" i.keys i.cells i.width tag = .ok text ∧
    h.tagged = false ∧ h.body = text ++ "table(path, 0)\n"

variable {i : Input} {h : ModuleProof.Host}

theorem recover (w : Wrote i h) :
    read (ModuleProof.code h) = some (.plain i.program idle) := by
  obtain ⟨tag,text,flag,printed,plain,body⟩ := w.calls
  obtain ⟨n,code,tagged,emitted,parsed⟩ :=
    roundtrip i.keys i.cells i.width i.count i.length i.size ""
  rw [flag] at tagged
  have same : tag = n := by simpa using tagged
  subst n
  rw [printed] at emitted
  have eq : text = code := by simpa using emitted
  have spelling : ModuleProof.code h = opening ++ code ++ closing := by
    simp [ModuleProof.code,plain,body,eq,opening,closing,String.append_assoc]
  simp only [read,parseBody,spelling,String.toList_append,List.append_assoc,eat_ok,Option.bind_eq_bind,
    Option.bind_some,parsed]
  simp [Input.program]

variable {n : Nat} {rules : Routing.Rules n}

/-- Local row facts suffice. No native branches are needed for indices
    outside the slice of partitioned states. -/
structure Rows (rules : Routing.Rules n) (i : Input) where
  build : Build rules i.program
  plan : PlainLayoutProof.Plan
  packed : ArrayData plan i.program
  entry : plan.table 0#usize = true
  initial : plan.offset 0#usize = 0
  allRows : ∀ (q : Usize) r, build.locations.val[q.val]? = some r → plan.table q = true
  winner : ∀ (q : Usize) r, build.locations.val[q.val]? = some r →
    plan.winner q = (build.plan.output r).map UScalar.val
  destination : ∀ (q : Usize) r, build.locations.val[q.val]? = some r → ∀ b, Path.graphic b →
    packed.dest q b = (build.plan.edge r (ControlProof.column 0 b)).1
  terminal : ∀ (q : Usize) r, build.locations.val[q.val]? = some r → plan.terminal q = true →
    ∀ b, Path.graphic b → packed.dest q b = q

theorem built (w : Wrote i h) (r : Rows rules i) :
    ∃ a, read (ModuleProof.code h) = some a ∧ Built rules a := by
  refine ⟨_, recover w, .plain r.build ?_ (complete _ rfl)⟩
  exact {
    plan := r.plan
    packed := r.packed
    entry := by simp [PlainLayoutProof.location,r.entry,r.initial,Input.program,base]
    winner := r.winner
    destination := r.destination
    terminal := r.terminal
    answer := fun q row hit absent => by simp [r.allRows q row hit] at absent
    native := fun q row hit absent => by simp [r.allRows q row hit] at absent
  }

theorem selection (w : Wrote i h) (r : Rows rules i) (p : Path.Bytes)
    (valid : Path.Canonical p) :
    (read (ModuleProof.code h)).bind (fun a => a.run p n) = some (Routing.select rules p) := by
  obtain ⟨a,parse,correct⟩ := built w r
  rw [parse,Option.bind_some]
  exact DecisionProof.selection correct valid

end GateStudy.TableOnly

#print axioms GateStudy.TableOnly.built
#print axioms GateStudy.TableOnly.selection
