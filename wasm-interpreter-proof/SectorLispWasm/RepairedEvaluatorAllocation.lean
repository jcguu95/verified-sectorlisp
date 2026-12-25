import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvlisControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Allocation changes only count/fuel/steps globals; ensure and cell stores change memory.
This is a statement about the actual final store, not an assumed execution frame. -/
theorem evaluator_allocation_global_frame (s : StoreRecord) (inst : Instance) (m : Memory) (count : Nat)
    (h : AllocContext s inst m count) (p q : Ptr) (index : Nat)
    (countOther : h.countIndex≠index) (fuelOther : h.fuelIndex≠index) (stepsOther : h.stepsIndex≠index) :
    (fullAllocStore s m count h p q).globals[index]?=s.globals[index]? := by
  let ticked:=tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let ensured:=ensureStore ticked m (allocEnd count)
  change (writeGlobal _ h.countIndex h.countGlobal _).globals[index]?=_
  rw [global_write_other _ h.countIndex index _ _ countOther]
  change ensured.globals[index]?=s.globals[index]?
  rw [(ensureStore_fields ticked m (allocEnd count)).2.2]
  dsimp only [ticked,tickStore]
  rw [global_write_other _ h.stepsIndex index _ _ stepsOther,
    global_write_other _ h.fuelIndex index _ _ fuelOther]

/-- One complete alloc12 call retains the full evaluator state, including zero initial-count,
dynamic bookkeeping, atomic fields, ordered names and the actual memory-growth budget.
The run and every postcondition are proved from concrete entry facts. -/
theorem evaluator_alloc_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (fuel finish : Nat) (steps cache pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (p q : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st m) (names : ReadMemory env.toReadRuntime st.data.heap st.data.next finish dynamic m)
    (pages : ScanMemory bounds m) (positive : 0<fuel) (room : st.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst)
    (hp : Encodable p) (hq : Encodable q) :
    let h:=state.toReadRuntimeState.allocContext pages positive room layout
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)],w⟩
      ⟨fullAllocStore s m st.data.next h p q,caller,[const32 (runtimeWord (.cell st.data.next))],w⟩ ∧
    EvaluatorState env (AssemblyLisp.alloc st p q).data.next (fuel-1) finish (steps+1) cache pending
      (BitVec.ofNat 32 bounds.scratch) hits (fullAllocStore s m st.data.next h p q)
      (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    EvalMemory (AssemblyLisp.alloc st p q)
      (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    ReadMemory env.toReadRuntime (AssemblyLisp.alloc st p q).data.heap (AssemblyLisp.alloc st p q).data.next
      finish dynamic (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    ScanMemory bounds (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    Encodable (.cell st.data.next) := by
  dsimp only
  let h:=state.toReadRuntimeState.allocContext pages positive room layout
  obtain ⟨run,readerState,stored⟩:=state.toReadRuntimeState.allocExecution pages positive room layout st.data.heap
    memory.stored p q caller instanceEq
  obtain ⟨actions,browser,same⟩:=browser_run_of_reduceTrans run b w
  have endBound:=h.endBound
  have finishEq:=allocEnd_toNat st.data.next (by omega)
  have capacity : cellAddress st.data.next+8≤lengthMem (ensuredMemory m (allocEnd st.data.next)) := by
    rw [←finishEq]; exact ensuredMemory_covers m (allocEnd st.data.next) h.old h.wholePages
  have below : cellAddress st.data.next+8≤bounds.scratch := by unfold cellAddress at layout ⊢; omega
  have encoded : Encodable (.cell st.data.next) := by
    change 32768+4*st.data.next<4294967296; unfold cellAddress at endBound; omega
  have initial : (fullAllocStore s m st.data.next h p q).globals[0]?=s.globals[0]? :=
    evaluator_allocation_global_frame s env.inst m st.data.next h p q 0 (by change 1≠0; decide) (by change 3≠0; decide) (by change 4≠0; decide)
  have dynamicFrame : (fullAllocStore s m st.data.next h p q).globals[11]?=s.globals[11]? :=
    evaluator_allocation_global_frame s env.inst m st.data.next h p q 11 (by change 1≠11; decide) (by change 3≠11; decide) (by change 4≠11; decide)
  refine ⟨actions,?_,?_,memory.afterAlloc p q hp hq encoded (by omega) capacity,?_,pages.afterAlloc _ p q below,?_,encoded⟩
  · simpa only [same] using browser
  · refine ⟨?_,initial.trans state.initialLookup,dynamicFrame.trans state.dynamicLookup⟩
    simpa only [AssemblyLisp.alloc,Lisp.alloc] using readerState
  · dsimp only [AssemblyLisp.alloc,Lisp.alloc,SectorLisp.write]
    exact names.afterAlloc p q state.finishBound capacity
  · rw [cellMemory_length _ _ _ _ capacity]; exact ensuredMemory_length_mono _ _

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_allocation_global_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_alloc_correct
