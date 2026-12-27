import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseNilSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The opening-token rule composes the uniform list induction hypothesis through the
actual object29 entry, tick, opening test, host hit, nested list30 call and caller return.
The premise is the source child's uniform simulation, not a supplied successful machine run. -/
theorem read_precise_opening_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (child : PreciseReadListSimulation env bounds b st out value events cost) :
    PreciseReadObjectSimulation env bounds b [BitVec.ofNat 8 40] st out value events (1+cost) := by
  intro s caller m w fuel steps dynamic inputs stored nonzero tokenFits
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let w1:=hitWorld w 29
  let f:=readObjectFrame env 1
  have childInputs : PreciseReaderInputs env bounds st out cost s1 f m w1 (fuel-1) (steps+1) dynamic := by
    refine ⟨inputs.state.afterTick positive,inputs.representation,inputs.scanMemory,
      inputs.limits,inputs.heapSpace,inputs.atomSpace,inputs.queueBound,?_,rfl,?_,inputs.valid,?_,?_,?_⟩
    · have enough:=inputs.enough; omega
    · simpa only [ScanInput,w1,hitWorld] using inputs.input
    · simpa only [w1,hitWorld] using inputs.noMutations
    · simpa only [w1,hitWorld] using inputs.outputRoom
    · simpa only [w1,hitWorld] using inputs.eventRoom
  obtain ⟨actions,s',m',w',dynamic',consumed,run,state',memory',scanMemory',growth,sourceEffects,effects,input',childGlobals,childBytes⟩:=
    child s1 f m w1 (fuel-1) (steps+1) dynamic childInputs
  have childRun : BrowserRun b actions ⟨s1,f,[.basic (.call 30)],w1⟩
      ⟨s',f,[const32 (runtimeWord value)],w'⟩ := run
  have address : bounds.scratch+1<4294967296 := by have bound:=bounds.addressBound; omega
  obtain ⟨allActions,allRun⟩:=read_object_list_composition env b s s' caller m w w'
    st.eval.data.next fuel st.finish bounds.scratch steps (BitVec.ofNat 32 st.eval.cache.toNat)
    (extendedByte st.pending) value inputs.state inputs.representation.memory.atomMemory stored address
    positive inputs.instanceEq actions childRun
  have fuelEq : fuel-1-cost=fuel-(1+cost) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (1+cost) := by
    rw [Nat.add_comm 1 cost]; exact scan_steps_succ steps cost
  refine ⟨allActions,s',m',w',dynamic',consumed,?_,?_,memory',scanMemory',growth,sourceEffects,?_,input',(reader_tick_frame env s fuel steps).trans childGlobals,childBytes⟩
  · simpa only [List.length_singleton,BitVec.ofNat_eq_ofNat] using allRun
  · simpa only [fuelEq,stepsEq] using state'
  · simpa only [List.nil_append] using (ScanEffects.hit w 29).trans effects

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_opening_simulation
