import SectorLispWasm.InitialRuntime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.InitializedStore
open Wasm ModuleInitialization
/-- Deterministic result of ACTUAL data initialization. The failure fallback is
proved unreachable below from the already established actual bounds. -/
def store : StoreRecord := match initMems allocated inst (dataOffsets.map AddressOperand.unsigned) module.data with
  | .ok s=>s
  | .error _=>allocated
/-- No data-initialization success or final state is assumed. -/
theorem initializes : initMems allocated inst (dataOffsets.map AddressOperand.unsigned) module.data=.ok store := by
  obtain ⟨sEnd,h,_⟩:=InitializationFrames.initialized_exists
  unfold store
  rw [h]
/-- The full decoded module instantiates to this deterministic data-written store. -/
theorem instantiates : Instantiate hostStore module imports ((store,inst,exports),none) := by
  refine ⟨moduleType.imports,moduleType.exports,allocated,globalValues,[],dataOffsets,
    module_typed,imports_typed,allocation_correct,globals_evaluate inst allocated,
    elements_evaluate inst allocated,data_evaluate inst allocated,
    element_bounds,data_bounds,no_start,?_⟩
  simpa [initTabs,module_no_start_elements.2] using initializes
/-- All initial profiles survive actual data writes. -/
theorem frame : store.funcs=allocated.funcs ∧ store.tables=allocated.tables ∧ store.globals=allocated.globals := by
  obtain ⟨hf,ht,hg,_,_⟩:=InitializationFrames.initMems_frame initializes
  exact ⟨hf,ht,hg⟩
/-- Deterministic initialized memory still has exactly one page and its full type. -/
theorem memory_profile : store.mems.map lengthMem=[65536] ∧ store.mems.map Memory.type=[⟨.i32,⟨1,some 2048⟩⟩] := by
  obtain ⟨_,_,_,hl,ht⟩:=AllocatedProfile.initialized_profiles initializes
  exact ⟨hl,ht⟩
/-- The actual initialized store has one memory, suitable for the runtime's address0. -/
theorem memory_exists : ∃ m : Memory, store.mems=[m] ∧ lengthMem m=65536 ∧ m.type=⟨.i32,⟨1,some 2048⟩⟩ := by
  obtain ⟨hl,ht⟩:=memory_profile
  cases h : store.mems with
  | nil => simp [h] at hl
  | cons m ms =>
    cases ms with
    | nil => simp only [h,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hl ht
             exact ⟨m,rfl,hl,ht⟩
    | cons n ns => simp [h] at hl
/-- Exact reader/evaluator entry state is DERIVED from actual initialized globals
and memory. Builtin spelling representation remains a separate source obligation. -/
theorem reader_state (builtins : List (Nat × List X86.Byte)) (count : builtins.length=12) :
    ∃ m : Memory, ReadRuntimeState (InitialRuntime.runtime builtins count).toReadRuntime
      0 1000000 478 0 0 0 0 store m := by
  obtain ⟨m,hm,_,_⟩:=memory_exists
  let env:=InitialRuntime.runtime builtins count
  have g:=frame.2.2
  have lookup (i : Nat) : store.globals[i]?=allocated.globals[i]? := by rw [g]
  refine ⟨m,?_,?_,?_,?_,by decide⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by decide,by decide,?_⟩
  · exact frame.1
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [hm];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
  · rw [lookup];rfl
/-- Complete actual Eval22 NIL execution from the deterministic instantiated store.
This is an initialized execution case, not the separate run36/browser warm-up. -/
theorem eval_nil (builtins : List (Nat × List X86.Byte)) (count : builtins.length=12)
    (b : HostBindings) (w : HostWorld) (caller : Frame)
    (instanceEq : caller.inst=ModuleInitialization.inst) :
    ∃ (actions : List BrowserAction), BrowserRun b actions
      ⟨store,caller,[const32 0,const32 0,.basic (.call 22)],w⟩
      ⟨scanTickStore (InitialRuntime.runtime builtins count).toScanRuntime store 1000000 0,
        caller,[const32 0],hitWorld w 0⟩ := by
  obtain ⟨m,state⟩:=reader_state builtins count
  let env:=InitialRuntime.runtime builtins count
  obtain ⟨actions,run,_⟩:=eval_nil_call env.toReadRuntime b store caller m w
    0 1000000 478 0 0 0 0 (.atom 0) 22 22 [.i32] 0 EvalBody.evalRest
    state (by decide) instanceEq env.evalBinding env.evalClosure
  exact ⟨actions,run⟩
end SectorLisp.WasmBridge.InitializedStore
#print axioms SectorLisp.WasmBridge.InitializedStore.initializes
#print axioms SectorLisp.WasmBridge.InitializedStore.instantiates
#print axioms SectorLisp.WasmBridge.InitializedStore.frame
#print axioms SectorLisp.WasmBridge.InitializedStore.memory_profile
#print axioms SectorLisp.WasmBridge.InitializedStore.memory_exists
#print axioms SectorLisp.WasmBridge.InitializedStore.reader_state

#print axioms SectorLisp.WasmBridge.InitializedStore.eval_nil
