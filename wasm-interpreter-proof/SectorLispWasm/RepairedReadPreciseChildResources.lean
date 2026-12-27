import SectorLispWasm.RepairedReadChildResources
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseOpeningSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Source prefix observations and the actual memory/host postcondition derive all resources
for a recursive child. Final source sizes, not any future machine state, bound child capacity. -/
theorem PreciseReaderInputs.afterPrefix {env : ReadRuntime} {bounds : ScanBounds}
    {st out middle childOut : AssemblyReader.ReaderState} {cost childCost used consumed : Nat}
    {s s' : StoreRecord} {caller childCaller : Frame} {m m' : Memory} {w w' : HostWorld}
    {fuel : Nat} {steps : I32} {dynamic dynamic' : List (Nat × List X86.Byte)}
    (inputs : PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    {events : List X86.BiosEvent}
    (sourceEffects : ReadSourceEffects browserReaderContext st middle events consumed)
    (effects : ScanEffects w w' (st.eval.world.keys.take consumed))
    (state : ReadRuntimeState env middle.eval.data.next (fuel-used) middle.finish
      (steps+BitVec.ofNat 32 used) (BitVec.ofNat 32 middle.eval.cache.toNat)
      (extendedByte middle.pending) (BitVec.ofNat 32 bounds.scratch) s' m')
    (memory : ReaderMemory env middle dynamic' m') (scanMemory : ScanMemory bounds m')
    (_growth : lengthMem m≤lengthMem m') (instanceEq : childCaller.inst=env.inst)
    (costBound : used+childCost≤cost) (heapBound : childOut.eval.data.next≤out.eval.data.next)
    (atomBound : childOut.finish≤out.finish) :
    PreciseReaderInputs env bounds middle childOut childCost s' childCaller m' w' (fuel-used)
      (steps+BitVec.ofNat 32 used) dynamic' := by
  have queue : middle.eval.world.keys.length≤st.eval.world.keys.length := by
    rw [sourceEffects.keys,List.length_drop]; omega
  refine ⟨state,memory,scanMemory,inputs.limits,
    Nat.le_trans heapBound inputs.heapSpace,Nat.le_trans atomBound inputs.atomSpace,
    Nat.le_trans queue inputs.queueBound,?_,instanceEq,?_,?_,?_,?_,?_⟩
  · have enough:=inputs.enough; omega
  · rw [sourceEffects.keys]; exact inputs.input.afterEffects effects sourceEffects.bound
  · intro key member
    rw [sourceEffects.keys] at member
    exact inputs.valid key (List.mem_of_mem_drop member)
  · exact effects.mutations.trans inputs.noMutations
  · have all:=inputs.outputRoom
    have prefixLength:=effects.output_length
    have partition :
        (st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length=
        ((st.eval.world.keys.take consumed).flatMap (AssemblyReader.keyRequests browserReaderContext)).length+
        ((st.eval.world.keys.drop consumed).flatMap (AssemblyReader.keyRequests browserReaderContext)).length := by
      rw [←List.length_append,←List.flatMap_append,List.take_append_drop]
    rw [sourceEffects.keys]; omega
  · have all:=inputs.eventRoom
    have prefixLength:=effects.events_length
    have partition :
        (st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length=
        ((st.eval.world.keys.take consumed).flatMap (AssemblyReader.keyEvents browserReaderContext)).length+
        ((st.eval.world.keys.drop consumed).flatMap (AssemblyReader.keyEvents browserReaderContext)).length := by
      rw [←List.length_append,←List.flatMap_append,List.take_append_drop]
    rw [sourceEffects.keys]; omega

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.afterPrefix
