import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadAllocation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Both physical cons stores are above the atom/name table; ensure retains old bytes. -/
theorem read_allocation_atom_frame (m : Memory) (count : Nat) (p q : Ptr)
    (room : cellAddress count+8≤lengthMem (ensuredMemory m (allocEnd count))) :
    ScanPreserves m (cellMemory (ensuredMemory m (allocEnd count)) count p q) 65536 := by
  intro address below
  rw [cellMemory_view _ _ _ _ room]
  rw [storeCell_outside p q (Or.inl (by simp only [cellAddress]; omega)),ensuredMemory_view]

/-- The same declared page budget covers complete allocation and remains available to later scans. -/
theorem ScanMemory.afterAlloc {bounds : ScanBounds} {m : Memory} (memory : ScanMemory bounds m)
    (count : Nat) (p q : Ptr) (below : cellAddress count+8≤bounds.scratch) :
    ScanMemory bounds (cellMemory (ensuredMemory m (allocEnd count)) count p q) := by
  obtain ⟨old,whole,oldBound⟩:=memory.pages
  have endBound : cellAddress count+8<4294967296 := by have cap:=bounds.addressBound; omega
  have finish:=allocEnd_toNat count endBound
  have target : ceilingPages (allocEnd count).toNat≤bounds.maxPages := by
    rw [finish]; have cap:=bounds.pageBound; unfold ceilingPages at cap ⊢; omega
  obtain ⟨pages,pageLength,pageBound⟩:=ensuredMemory_pages m (allocEnd count) old bounds.maxPages whole oldBound target
  have room : cellAddress count+8≤lengthMem (ensuredMemory m (allocEnd count)) := by
    rw [←finish]; exact ensuredMemory_covers m (allocEnd count) old whole
  have length:=cellMemory_length (ensuredMemory m (allocEnd count)) count p q room
  have fields:=ensuredMemory_type_fields m (allocEnd count)
  refine ⟨fields.1.trans memory.address,⟨pages,length.trans pageLength,pageBound⟩,?_⟩
  change (ensuredMemory m (allocEnd count)).type.limits.max.all (bounds.maxPages≤·)=true
  rw [fields.2]; exact memory.maximum

/-- Allocation retains all names and frontier while representing exactly the source cons update. -/
theorem ReadMemory.afterAlloc {env : ReadRuntime} {heap : Heap} {count finish : Nat}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReadMemory env heap count finish dynamic m) (p q : Ptr)
    (frontier : finish≤32768)
    (room : cellAddress count+8≤lengthMem (ensuredMemory m (allocEnd count))) :
    ReadMemory env (fun a=>if a=count then some (p,q) else heap a) (count+1) finish dynamic
      (cellMemory (ensuredMemory m (allocEnd count)) count p q) := by
  have frame:=read_allocation_atom_frame m count p q room
  have table : 32768+4*(0+env.builtins.length)≤65536 := by rw [env.builtinCount]; omega
  refine ⟨memory.builtinNames.afterScan frame table ?_,memory.dynamicNames.afterScan frame (by omega),
    memory.builtinBefore,heapStored_cellMemory (heapStored_ensuredMemory memory.heap (allocEnd count)) p q room,?_,?_,?_⟩
  · intro j offset name found
    have below:=memory.builtinBefore j offset name found; omega
  · rw [cellMemory_length _ _ _ _ room]
    exact Nat.le_trans memory.atomMemory (ensuredMemory_length_mono _ _)
  · intro index before
    rw [cellMemory_length _ _ _ _ room]
    by_cases old : index<count
    · exact Nat.le_trans (memory.heapCapacity index old) (ensuredMemory_length_mono _ _)
    · have same : index=count := by omega
      simpa only [same] using room
  · intro address afterEnd below
    rw [frame address (by omega)]
    exact memory.atomTail address afterEnd below

/-- Concrete physical allocation represents the original source reader's allocState. -/
theorem ReaderMemory.afterAlloc {env : ReadRuntime} {st : AssemblyReader.ReaderState}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m) (p q : Ptr) (frontier : st.finish≤32768)
    (room : cellAddress st.eval.data.next+8≤lengthMem (ensuredMemory m (allocEnd st.eval.data.next))) :
    ReaderMemory env (AssemblyReader.allocState st p q) dynamic
      (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) := by
  refine ⟨memory.records,?_⟩
  dsimp only [AssemblyReader.allocState,AssemblyLisp.alloc,Lisp.alloc]
  exact memory.memory.afterAlloc p q frontier room


/-- Full alloc12 execution and exact reader/source/memory consequences, with no callee assumption. -/
theorem reader_alloc_correct (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld)
    (fuel : Nat) (steps : I32) (dynamic : List (Nat × List X86.Byte)) (p q : Ptr)
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat)
      (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ReaderMemory env st dynamic m) (scanMemory : ScanMemory bounds m)
    (positive : 0<fuel) (room : st.eval.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst) :
    let h:=state.allocContext scanMemory positive room layout
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)],w⟩
      ⟨fullAllocStore s m st.eval.data.next h p q,caller,[const32 (runtimeWord (.cell st.eval.data.next))],w⟩ ∧
    ReadRuntimeState env (AssemblyReader.allocState st p q).eval.data.next (fuel-1) (AssemblyReader.allocState st p q).finish
      (steps+1) (BitVec.ofNat 32 (AssemblyReader.allocState st p q).eval.cache.toNat)
      (extendedByte (AssemblyReader.allocState st p q).pending) (BitVec.ofNat 32 bounds.scratch)
      (fullAllocStore s m st.eval.data.next h p q)
      (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) ∧
    ReaderMemory env (AssemblyReader.allocState st p q) dynamic
      (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) ∧
    ScanMemory bounds (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) ∧
    lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) ∧
    ReaderStoreFrame s (fullAllocStore s m st.eval.data.next h p q) ∧
    ScanPreserves m (cellMemory (ensuredMemory m (allocEnd st.eval.data.next)) st.eval.data.next p q) st.finish := by
  dsimp only
  let h:=state.allocContext scanMemory positive room layout
  obtain ⟨run,state',heap'⟩:=state.allocExecution scanMemory positive room layout st.eval.data.heap memory.memory.heap p q caller instanceEq
  obtain ⟨actions,browser,same⟩:=browser_run_of_reduceTrans run b w
  have endBound:=h.endBound
  have finish:=allocEnd_toNat st.eval.data.next (by omega)
  have capacity : cellAddress st.eval.data.next+8≤lengthMem (ensuredMemory m (allocEnd st.eval.data.next)) := by
    rw [←finish]; exact ensuredMemory_covers m (allocEnd st.eval.data.next) h.old h.wholePages
  have below : cellAddress st.eval.data.next+8≤bounds.scratch := by unfold cellAddress at layout ⊢; omega
  refine ⟨actions,?_,?_,memory.afterAlloc p q state.finishBound capacity,scanMemory.afterAlloc _ p q below,?_,?_,?_⟩
  · simpa only [same] using browser
  · simpa only [AssemblyReader.allocState,AssemblyLisp.alloc,Lisp.alloc] using state'
  · rw [cellMemory_length _ _ _ _ capacity]; exact ensuredMemory_length_mono _ _

  · intro index h1 _ h3 h4 _ _
    exact reader_allocation_global_frame s env.inst m st.eval.data.next h p q index
      (by change 1≠index; exact h1.symm) (by change 3≠index; exact h3.symm) (by change 4≠index; exact h4.symm)

  · exact (read_allocation_atom_frame m st.eval.data.next p q capacity).restrict (by have h:=state.finishBound; omega)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_allocation_atom_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.ScanMemory.afterAlloc
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadMemory.afterAlloc
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.afterAlloc
#print axioms SectorLisp.WasmBridge.RepairedReader.reader_alloc_correct
