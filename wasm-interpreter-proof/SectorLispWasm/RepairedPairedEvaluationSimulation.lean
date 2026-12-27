import SectorLispWasm.RepairedSavedPairing
import SectorLispWasm.RepairedRawEvaluationPrefix

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Source/actual heaps may differ. Defined original atomic fields remain a
partial record view; cache and source BIOS world agree at each child boundary. -/
structure PairedEvaluationState (source actual : AssemblyLisp.EvalState)
    (sigma : Nat → Nat) (names : SourceNames) : Prop where
  heap : HeapPairing source.data actual.data sigma
  cache : source.cache=actual.cache
  world : source.world=actual.world
  included : PartialFieldLift.Included source names
  atoms : AtomFields source

/-- A full actual child execution together with its resulting heap map. Saved
entry pointers keep their exact earlier mapping. This is a conditional contract,
not a claim that all original PRINT aliases or all18 constructors satisfy it. -/
def PairedEvaluationResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : List AdministrativeInstruction) (fuel : Nat) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau, PairedEvaluationState out actual tau names ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationResult env bounds b actual names (mapPtr tau result) events cost ceiling
      code fuel steps s caller m w

/-- Both recursive child IHs quantify over the same actual initial heaps,
full machine resources and maps. No future target state is an input oracle. -/
def PairedEvaluationSimulation (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (before after : SourceNames) (result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : (Nat → Nat) → Frame → List AdministrativeInstruction) : Prop :=
  ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    PairedEvaluationState source actual sigma before →
    RawRecordEvaluationInputs env bounds actual events cost ceiling before fuel steps pending hits s caller m w dynamic →
    PairedEvaluationResult env bounds b source out sigma after result events cost ceiling
      (code sigma caller) fuel steps s caller m w

/-- Transport an original source trace between paired current child states. -/
theorem PairedEvaluationState.trace {source middle actual actualMiddle : AssemblyLisp.EvalState}
    {sigma tau : Nat → Nat} {before after : SourceNames} {events : List X86.BiosEvent}
    (initial : PairedEvaluationState source actual sigma before)
    (final : PairedEvaluationState middle actualMiddle tau after)
    (trace : SourceTraceEffects source middle events) : SourceTraceEffects actual actualMiddle events := by
  change SourceWorldEffects actual.world actualMiddle.world events
  rw [←initial.world,←final.world]
  exact trace

/-- Actual allocation preserves the partial source field view and full pairing,
using the head word saved before the tail child changed the map. -/
theorem PairedEvaluationState.alloc {source actual : AssemblyLisp.EvalState}
    {sigma tau : Nat → Nat} {names : SourceNames} {mark : Nat} {head tail : Ptr}
    (paired : PairedEvaluationState source actual tau names) (saved : SavedPairMap mark sigma tau)
    (oldHead : OldPtr mark head) :
    PairedEvaluationState (AssemblyLisp.alloc source head tail)
      (AssemblyLisp.alloc actual (mapPtr sigma head) (mapPtr tau tail)) tau names ∧
    mapPtr tau (.cell source.data.next)=.cell actual.data.next := by
  obtain ⟨heap,root⟩:=saved_pair_allocation paired.heap saved oldHead
  exact ⟨⟨heap,paired.cache,paired.world,paired.included,paired.atoms⟩,root⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.alloc
