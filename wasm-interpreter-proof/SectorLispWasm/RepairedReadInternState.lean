import SectorLispWasm.RepairedReadRuntime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- The real intern cache assignment retains every other shared reader field. -/
theorem ReadRuntimeState.afterCache {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (word : I32) :
    ReadRuntimeState env count fuel finish steps word pending scratch
      (writeGlobal s 7 {env.cacheTemplate with val := .int32 cache} (.int32 word)) m := by
  let updated := writeGlobal s 7 {env.cacheTemplate with val := .int32 cache} (.int32 word)
  have other (j : Nat) (different : 7≠j) : updated.globals[j]?=s.globals[j]? := global_write_other _ 7 j _ _ different
  refine ⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,?_,?_,?_,state.finishBound⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · simpa only using global_write_lookup s 7 {env.cacheTemplate with val := .int32 cache} (.int32 word) state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup

/-- Real memory0 replacement keeps all globals and supplies the exact new memory lookup. -/
theorem ReadRuntimeState.afterMemory {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (m' : Memory) :
    ReadRuntimeState env count fuel finish steps cache pending scratch (internMemoryStore s m') m' := by
  refine ⟨⟨state.funcs,state.countLookup,state.fuelLookup,state.stepsLookup,state.cacheLookup,state.pendingLookup,
    state.scratchLookup,state.countFits,state.fuelFits,?_⟩,state.frontierLookup,state.atomLookup,state.heapLimitLookup,state.finishBound⟩
  exact internMemoryStore_lookup s m m' state.memory

/-- Real frontier assignment changes only the represented frontier. -/
theorem ReadRuntimeState.afterFrontier {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (finish' : Nat) (bound : finish'≤32768) :
    ReadRuntimeState env count fuel finish' steps cache pending scratch
      (writeGlobal s 2 {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)}
        (.int32 (BitVec.ofNat 32 finish'))) m := by
  let updated := writeGlobal s 2 {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)}
    (.int32 (BitVec.ofNat 32 finish'))
  have other (j : Nat) (different : 2≠j) : updated.globals[j]?=s.globals[j]? := global_write_other _ 2 j _ _ different
  refine ⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,?_,?_,?_,bound⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · rw [other 7 (by decide)]; exact state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · simpa only using global_write_lookup s 2 {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)}
      (.int32 (BitVec.ofNat 32 finish')) state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup

/-- The complete exact intern result retains the common state with the independent source frontier. -/
theorem ReadRuntimeState.afterIntern {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (token : List X86.Byte) (records : List (Nat × List X86.Byte))
    (newBound : X86.firstInitialName token records=none → finish+token.length+1≤32768) :
    ReadRuntimeState env count fuel (X86.internName token records finish).finish steps
      (BitVec.ofNat 32 token.length+1) pending scratch
      (internResultStore s m token records finish {env.cacheTemplate with val := .int32 cache}
        {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)})
      (internResultMemory m token records finish) := by
  have cached := state.afterCache (BitVec.ofNat 32 token.length+1)
  cases lookup : X86.firstInitialName token records with
  | some symbol => simpa only [internResultStore,internResultMemory,X86.internName,lookup] using cached
  | none =>
    simpa only [internResultStore,internResultMemory,X86.internName,lookup] using
      (cached.afterMemory (internCreatedMemory m finish token)).afterFrontier (finish+token.length+1) (newBound lookup)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterCache
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterMemory
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterFrontier
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterIntern
