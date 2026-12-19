import Contract.Input

/- The Rust domain refines the Nix domain by successful compilation alone.
   No source interpreter, generated-code evaluator or comparison enters it. -/
namespace GateStudy.Contract

/-- The actual inputs to the target build. The three files must come
    from a single run, including the Nix renderer's site.rs. -/
structure Files where
  site : ByteArray
  selectors : ByteArray
  policies : ByteArray

/-- Fix the build context (including the target and toolchain) before
    quantifying over configurations. Generation includes render.nix and
    the host-side build script. rustc consumes exactly those outputs.
    Keep the full configuration here. Two sites with the same decision
    projection can still have distinct listener settings and site.rs files. -/
structure Build (Config Program : Type) where
  codegen : Config → Except String Files
  rustc : Files → Except String Program

variable {α Config Program : Type}

def Build.run (b : Build Config Program) (config : Config) : Except String Program :=
  match b.codegen config with
  | .error msg => .error msg
  | .ok files => b.rustc files

/-- Every successful build of a Nix-valid input. No conditions on what
    the program does, or on the cost or size of the generated machine. -/
structure RustAccepted (project : Config → Input α) (b : Build Config Program)
    (config : Config) (files : Files) (program : Program) : Prop where
  nix : NixValid (project config)
  generated : b.codegen config = .ok files
  compiled : b.rustc files = .ok program

/-- Hiding the intermediate files gives precisely Nix validity and success
    of the composed build. In particular no successful result is lost. -/
theorem accepted_iff (project : Config → Input α) (b : Build Config Program)
    (config : Config) (program : Program) :
    (∃ files, RustAccepted project b config files program) ↔
      NixValid (project config) ∧ b.run config = .ok program := by
  constructor
  · rintro ⟨files, h⟩
    exact ⟨h.nix, by simp [Build.run, h.generated, h.compiled]⟩
  · rintro ⟨nix, success⟩
    cases generated : b.codegen config with
    | error msg => simp [Build.run, generated] at success
    | ok files =>
      exact ⟨files, nix, generated, by simpa [Build.run, generated] using success⟩

end GateStudy.Contract
