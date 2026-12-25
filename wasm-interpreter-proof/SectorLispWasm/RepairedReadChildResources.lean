import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadOpeningSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- A successful source scan cannot produce more bytes than its accumulated token and keys.
This bound comes from the original scanner, independently of a successful machine execution. -/
theorem read_scan_token_bound (pending : X86.Byte) (token : List X86.Byte)
    (keys : List X86.BiosKey) (result : X86.TokenScanResult)
    (source : X86.scanToken pending token keys=some result) :
    result.token.length≤token.length+keys.length := by
  induction keys generalizing pending token result with
  | nil => simp [X86.scanToken] at source
  | cons key rest ih =>
    have append:=scan_append_length_bound pending token
    by_cases more : X86.tokenDecisionTarget pending (X86.normalizeEchoByte key.ascii)=88
    · rw [X86.scan_token_more pending token key rest more] at source
      cases nextSource : X86.scanToken (X86.normalizeEchoByte key.ascii) (X86.appendTokenByte pending token) rest with
      | none => simp [nextSource] at source
      | some next =>
        have same : {next with consumed:=next.consumed+1}=result := by
          simpa only [nextSource,Option.map_some,Option.some.injEq] using source
        cases same
        have bound:=ih _ _ _ nextSource
        simp only [List.length_cons]; exact Nat.le_trans bound (by omega)
    · rw [X86.scan_token_stop pending token key rest more] at source
      cases Option.some.inj source
      simp only [List.length_cons]; omega

/-- Source prefix observations and the actual memory/host postcondition derive all resources
for a recursive child. Final source sizes, not any future machine state, bound child capacity. -/
theorem ReaderInputs.afterPrefix {env : ReadRuntime} {bounds : ScanBounds}
    {st out middle childOut : AssemblyReader.ReaderState} {cost childCost used consumed : Nat}
    {s s' : StoreRecord} {caller childCaller : Frame} {m m' : Memory} {w w' : HostWorld}
    {fuel : Nat} {steps : I32} {dynamic dynamic' : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    {events : List X86.BiosEvent}
    (sourceEffects : ReadSourceEffects browserReaderContext st middle events consumed)
    (effects : ScanEffects w w' (st.eval.world.keys.take consumed))
    (state : ReadRuntimeState env middle.eval.data.next (fuel-used) middle.finish
      (steps+BitVec.ofNat 32 used) (BitVec.ofNat 32 middle.eval.cache.toNat)
      (extendedByte middle.pending) (BitVec.ofNat 32 bounds.scratch) s' m')
    (memory : ReaderMemory env middle dynamic' m') (scanMemory : ScanMemory bounds m')
    (growth : lengthMem m≤lengthMem m') (instanceEq : childCaller.inst=env.inst)
    (costBound : used+childCost≤cost) (heapBound : childOut.eval.data.next≤out.eval.data.next)
    (atomBound : childOut.finish≤out.finish) :
    ReaderInputs env bounds middle childOut childCost s' childCaller m' w' (fuel-used)
      (steps+BitVec.ofNat 32 used) dynamic' := by
  have queue : middle.eval.world.keys.length≤st.eval.world.keys.length := by
    rw [sourceEffects.keys,List.length_drop]; omega
  refine ⟨state,memory,scanMemory,Nat.le_trans inputs.scratchCapacity growth,inputs.limits,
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

/-- Source and machine prefix effects compose over the same original input prefix. -/
theorem read_effects_trans {st middle out : AssemblyReader.ReaderState}
    {firstEvents secondEvents : List X86.BiosEvent} {first second : Nat} {w v z : HostWorld}
    (sourceFirst : ReadSourceEffects browserReaderContext st middle firstEvents first)
    (sourceSecond : ReadSourceEffects browserReaderContext middle out secondEvents second)
    (machineFirst : ScanEffects w v (st.eval.world.keys.take first))
    (machineSecond : ScanEffects v z (middle.eval.world.keys.take second)) :
    ReadSourceEffects browserReaderContext st out (firstEvents++secondEvents) (first+second) ∧
    ScanEffects w z (st.eval.world.keys.take (first+second)) := by
  refine ⟨sourceFirst.trans sourceSecond,?_⟩
  have effects:=machineFirst.trans machineSecond
  rw [sourceFirst.keys,←List.take_add] at effects
  exact effects

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_scan_token_bound
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderInputs.afterPrefix
#print axioms SectorLisp.WasmBridge.RepairedReader.read_effects_trans
