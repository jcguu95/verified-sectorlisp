import SectorLispWasm.AssocCorrect
import SectorLispWasm.ReadAllocationMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The common allocated-domain/encoding invariant survives the actual ensure/two-store update.
Future capacity is derived from the real grown memory, not assumed as a successful state. -/
theorem AssocMemory.afterAlloc {heap : Heap} {count : Nat} {m : Memory}
    (memory : AssocMemory heap count m) (p q : Ptr) (hp : Encodable p) (hq : Encodable q)
    (width : 32768+4*count<4294967296) (address : cellAddress count<4294967296)
    (capacity : cellAddress count+8≤lengthMem (ensuredMemory m (allocEnd count))) :
    AssocMemory (fun a=>if a=count then some (p,q) else heap a) (count+1)
      (cellMemory (ensuredMemory m (allocEnd count)) count p q) := by
  have growth : lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd count)) count p q) := by
    rw [cellMemory_length _ _ _ _ capacity]; exact ensuredMemory_length_mono _ _
  refine ⟨heapStored_cellMemory (heapStored_ensuredMemory memory.stored (allocEnd count)) p q capacity,?_,?_,?_,?_,?_⟩
  · intro index a c found
    by_cases equal : index=count
    · omega
    · simp only [equal,ite_false] at found
      have before:=memory.domain index a c found; omega
  · intro index before
    by_cases equal : index=count
    · subst index; exact width
    · exact memory.width index (by omega)
  · intro index before
    by_cases equal : index=count
    · subst index; exact address
    · exact memory.address index (by omega)
  · intro index before
    by_cases equal : index=count
    · subst index; rw [cellMemory_length _ _ _ _ capacity]; exact capacity
    · exact Nat.le_trans (memory.capacity index (by omega)) growth
  · intro index a c found
    by_cases equal : index=count
    · simp only [equal,ite_true,Option.some.injEq,Prod.mk.injEq] at found
      rcases found with ⟨rfl,rfl⟩; exact ⟨hp,hq⟩
    · simp only [equal,ite_false] at found
      exact memory.children index a c found

/-- One independently proved complete native allocation, retaining the common lookup
heap, ordered names, reader globals and declared memory-growth budget. -/
theorem pairlis_alloc_correct (env : AssocRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : Lisp.State) (fuel finish : Nat) (steps cache pending : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)) (p q : Ptr)
    (state : ReadRuntimeState env.toReadRuntime st.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : AssocMemory st.heap st.next m) (names : ReadMemory env.toReadRuntime st.heap st.next finish dynamic m)
    (pages : ScanMemory bounds m) (positive : 0<fuel) (room : st.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst)
    (hp : Encodable p) (hq : Encodable q) :
    ∃ actions s' m', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)],w⟩
      ⟨s',caller,[const32 (runtimeWord (.cell st.next))],w⟩ ∧
      ReadRuntimeState env.toReadRuntime (Lisp.alloc st p q).next (fuel-1) finish (steps+1) cache pending
        (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      AssocMemory (Lisp.alloc st p q).heap (Lisp.alloc st p q).next m' ∧
      ReadMemory env.toReadRuntime (Lisp.alloc st p q).heap (Lisp.alloc st p q).next finish dynamic m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧ Encodable (.cell st.next) ∧
      ReduceTrans (s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)])
        (s',caller,[const32 (runtimeWord (.cell st.next))]) := by
  let h:=state.allocContext pages positive room layout
  obtain ⟨run,state',stored⟩:=state.allocExecution pages positive room layout st.heap memory.stored p q caller instanceEq
  obtain ⟨actions,browser,same⟩:=browser_run_of_reduceTrans run b w
  have endBound : cellAddress st.next+8<4294967296 := by
    have bound:=bounds.addressBound; unfold cellAddress at layout ⊢; omega
  have finishEq:=allocEnd_toNat st.next endBound
  have capacity : cellAddress st.next+8≤lengthMem (ensuredMemory m (allocEnd st.next)) := by
    rw [←finishEq]; exact ensuredMemory_covers m (allocEnd st.next) h.old h.wholePages
  have below : cellAddress st.next+8≤bounds.scratch := by unfold cellAddress at layout ⊢; omega
  have encoded : Encodable (.cell st.next) := by
    change 32768+4*st.next<4294967296
    unfold cellAddress at endBound; omega
  refine ⟨actions,fullAllocStore s m st.next h p q,cellMemory (ensuredMemory m (allocEnd st.next)) st.next p q,?_,?_,?_,?_,pages.afterAlloc st.next p q below,?_,encoded,run⟩
  · simpa only [same] using browser
  · simpa only [Lisp.alloc] using state'
  · dsimp only [Lisp.alloc,SectorLisp.write]
    exact memory.afterAlloc p q hp hq encoded (by omega) capacity
  · dsimp only [Lisp.alloc,SectorLisp.write]
    exact names.afterAlloc p q state.finishBound capacity
  · rw [cellMemory_length _ _ _ _ capacity]; exact ensuredMemory_length_mono _ _

/-- Pairlis costs are positive and bound its monotone source allocations. -/
theorem pairlis_cost_bounds {st out : Lisp.State} {parameters arguments environment result : Ptr} {cost : Nat}
    (source : PairlisCost st parameters arguments environment out result cost) : 0<cost ∧ st.next≤out.next := by
  obtain ⟨bindings,budget,growth⟩:=pairlis_cost_allocation_count source
  omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.AssocMemory.afterAlloc
#print axioms SectorLisp.WasmBridge.pairlis_alloc_correct
#print axioms SectorLisp.WasmBridge.pairlis_cost_bounds
