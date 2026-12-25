import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadScanner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual heap-count assignment retains every other shared reader field. -/
theorem ReadRuntimeState.afterCount {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (count' : Nat) (bound : count'<4294967296) :
    ReadRuntimeState env count' fuel finish steps cache pending scratch
      (writeGlobal s 1 {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)}
        (.int32 (BitVec.ofNat 32 count'))) m := by
  let updated := writeGlobal s 1 {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)}
    (.int32 (BitVec.ofNat 32 count'))
  have other (j : Nat) (different : 1≠j) : updated.globals[j]?=s.globals[j]? := global_write_other _ 1 j _ _ different
  refine ⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,bound,state.fuelFits,state.memory⟩,?_,?_,?_,state.finishBound⟩
  · exact global_write_lookup s 1 {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)}
      (.int32 (BitVec.ofNat 32 count')) state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · rw [other 7 (by decide)]; exact state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup

/-- The common scanner memory budget also covers every legal heap allocation below scratch. -/
noncomputable def ReadRuntimeState.allocContext {env : ReadRuntime} {bounds : ScanBounds}
    {count fuel finish : Nat} {steps cache pending scratch : I32} {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (memory : ScanMemory bounds m) (positive : 0<fuel) (room : count<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) : AllocContext s env.inst m count := by
  let old:=Classical.choose memory.pages
  have whole:=(Classical.choose_spec memory.pages).1
  have oldBound:=(Classical.choose_spec memory.pages).2
  have endBelow : cellAddress count+8≤bounds.scratch := by unfold cellAddress at layout ⊢; omega
  have targetBound : ceilingPages (cellAddress count+8)≤bounds.maxPages := by
    have cap:=bounds.pageBound; unfold ceilingPages at cap ⊢; omega
  have cap : max old (ceilingPages (cellAddress count+8))≤bounds.maxPages := Nat.max_le.mpr ⟨oldBound,targetBound⟩
  have capacity : max old (ceilingPages (cellAddress count+8))≤m.type.address.pageLimit := by
    rw [memory.address]; change _≤65536; have fit:=bounds.pagesFit; omega
  have maximum : m.type.limits.max.all (max old (ceilingPages (cellAddress count+8))≤·)=true := by
    have maximum:=memory.maximum
    cases found : m.type.limits.max with
    | none => rfl
    | some limit => simp only [found,Option.all_some,decide_eq_true_eq] at maximum ⊢; omega
  refine {
    countIndex:=1,limitIndex:=5,fuelIndex:=3,stepsIndex:=4,
    tickAddress:=env.tickAddress,ensureAddress:=env.ensureAddress,requireAddress:=env.requireAddress,old:=old,
    countGlobal:={env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)},
    limitGlobal:={env.heapLimitTemplate with val:=.int32 (BitVec.ofNat 32 env.heapLimit)},
    fuelGlobal:={env.fuelTemplate with val:=.int32 (BitVec.ofNat 32 fuel)},
    stepsGlobal:={env.stepsTemplate with val:=.int32 steps},
    limit:=BitVec.ofNat 32 env.heapLimit,fuel:=BitVec.ofNat 32 fuel,steps:=steps,
    countBinding:=env.countBinding,limitBinding:=env.heapLimitBinding,fuelBinding:=env.fuelBinding,stepsBinding:=env.stepsBinding,
    countLookup:=state.countLookup,limitLookup:=state.heapLimitLookup,fuelLookup:=state.fuelLookup,stepsLookup:=state.stepsLookup,
    countValue:=rfl,limitValue:=rfl,fuelValue:=rfl,stepsValue:=rfl,
    fuelSteps:=by decide,fuelCount:=by decide,stepsCount:=by decide,fuelLimit:=by decide,stepsLimit:=by decide,
    fuelNonzero:=(state.toScanRuntimeState.tickContext positive).nonzero,
    room:=?_,tickBinding:=env.tickBinding,tickClosure:=?_,ensureBinding:=env.ensureBinding,ensureClosure:=?_,
    requireBinding:=env.requireBinding,requireClosure:=?_,memoryBinding:=env.memoryBinding,memoryLookup:=state.memory,
    wholePages:=whole,address:=memory.address,oldFits:=?_,endBound:=?_,capacity:=capacity,maximum:=maximum }
  · simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt env.heapLimitFits] using room
  · rw [state.funcs]; exact env.tickClosure
  · rw [state.funcs]; exact env.ensureClosure
  · rw [state.funcs]; exact env.requireClosure
  · have fit:=bounds.pagesFit; omega
  · have bound:=bounds.addressBound; omega

/-- Ensure's memory update is overwritten by the exact final cell memory; all other fields retain their value. -/
theorem internMemoryStore_afterEnsure (s : StoreRecord) (m n : Memory) (finish : I32) (bound : 0<s.mems.length) :
    internMemoryStore (ensureStore s m finish) n=internMemoryStore s n := by
  unfold ensureStore
  split
  · rw [updateListAt_eq_set _ _ _ bound]
    simp only [internMemoryStore,updSMem,List.set_set]
  · rfl

/-- Complete actual alloc12 retains the reader-specific frontier, cache, pending and limits. -/
theorem ReadRuntimeState.afterAlloc {env : ReadRuntime} {bounds : ScanBounds}
    {count fuel finish : Nat} {steps cache pending scratch : I32} {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (memory : ScanMemory bounds m) (positive : 0<fuel) (room : count<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (p q : Ptr) :
    let h:=state.allocContext memory positive room layout
    ReadRuntimeState env (count+1) (fuel-1) finish (steps+1) cache pending scratch
      (fullAllocStore s m count h p q)
      (cellMemory (ensuredMemory m (allocEnd count)) count p q) := by
  dsimp only
  let h:=state.allocContext memory positive room layout
  have bound : count+1<4294967296 := by have cap:=h.endBound; unfold cellAddress at cap; omega
  have retained:=((state.afterTick positive).afterMemory
    (cellMemory (ensuredMemory m (allocEnd count)) count p q)).afterCount (count+1) bound
  have initial : 0<(scanTickStore env.toScanRuntime s fuel steps).mems.length := by
    have found:=(state.afterTick positive).memory
    by_cases bound : 0<(scanTickStore env.toScanRuntime s fuel steps).mems.length
    · exact bound
    · have none:=List.getElem?_eq_none (l:=(scanTickStore env.toScanRuntime s fuel steps).mems) (i:=0) (by omega)
      rw [found] at none; contradiction
  have found:=ensureStore_lookup (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count)
    (state.afterTick positive).memory
  have ensured : 0<(ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count)).mems.length := by
    by_cases bound : 0<(ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count)).mems.length
    · exact bound
    · have none:=List.getElem?_eq_none (l:=(ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count)).mems) (i:=0) (by omega)
      rw [found] at none; contradiction
  have result : fullAllocStore s m count h p q =
      writeGlobal (internMemoryStore (scanTickStore env.toScanRuntime s fuel steps)
        (cellMemory (ensuredMemory m (allocEnd count)) count p q)) 1
        {env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)} (.int32 (BitVec.ofNat 32 (count+1))) := by
    unfold fullAllocStore allocatedStore
    change writeGlobal (updSMem (ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count))
      (updateListAt (ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count)).mems 0
        (cellMemory (ensuredMemory m (allocEnd count)) count p q))) 1
        {env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)} (.int32 (BitVec.ofNat 32 (count+1)))=_
    rw [updateListAt_eq_set _ _ _ ensured]
    change writeGlobal (internMemoryStore (ensureStore (scanTickStore env.toScanRuntime s fuel steps) m (allocEnd count))
      (cellMemory (ensuredMemory m (allocEnd count)) count p q)) 1
      {env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)} (.int32 (BitVec.ofNat 32 (count+1)))=_
    rw [internMemoryStore_afterEnsure _ _ _ _ initial]
  rw [result]; exact retained

/-- Full native allocation uses the corrected two-local actual closure and independently represented heap. -/
theorem ReadRuntimeState.allocExecution {env : ReadRuntime} {bounds : ScanBounds}
    {count fuel finish : Nat} {steps cache pending scratch : I32} {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (memory : ScanMemory bounds m) (positive : 0<fuel) (room : count<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (heap : Heap)
    (stored : HeapStored heap count (memoryView m.data)) (p q : Ptr)
    (caller : Frame) (instanceEq : caller.inst=env.inst) :
    let h:=state.allocContext memory positive room layout
    ReduceTrans (s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)])
      (fullAllocStore s m count h p q,caller,[const32 (runtimeWord (.cell count))]) ∧
    ReadRuntimeState env (count+1) (fuel-1) finish (steps+1) cache pending scratch
      (fullAllocStore s m count h p q) (cellMemory (ensuredMemory m (allocEnd count)) count p q) ∧
    HeapStored (fun a=>if a=count then some (p,q) else heap a) (count+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd count)) count p q).data) := by
  let h:=state.allocContext memory positive room layout
  obtain ⟨run,heap'⟩:=alloc_call_execution s caller env.inst m heap count env.allocAddress p q h
    (by rw [instanceEq]; exact env.allocBinding) (by rw [state.funcs]; exact env.allocClosure) stored
  exact ⟨run,state.afterAlloc memory positive room layout p q,heap'⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterCount
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.allocContext
#print axioms SectorLisp.WasmBridge.RepairedReader.internMemoryStore_afterEnsure
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterAlloc
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.allocExecution
