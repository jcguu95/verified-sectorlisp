import SectorLispWasm.RepairedReadPreciseAtomSimulation
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadHostFrame
import SectorLispWasm.RepairedReadPreciseListNil
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The original NIL list rule supplies the complete shared finite-resource simulation.
Entry, full scan, close test and native return are constructed by read_precise_list_nil_correct;
source consumption and growth derive the child-ready representation and resource postcondition. -/
theorem read_precise_nil_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (source : X86.scanToken st.pending [] st.eval.world.keys=some result)
    (closing : result.token=[BitVec.ofNat 8 41]) :
    PreciseReadListSimulation env bounds b st (AssemblyReader.scanState browserReaderContext st result) (.atom 0)
      (AssemblyReader.scanEvents browserReaderContext st result) (1+result.consumed) := by
  intro s caller m w fuel steps dynamic inputs
  have sourceEffects:=ReadSourceEffects.scan browserReaderContext st result source
  obtain ⟨frontier,table,heapBelow⟩:=inputs.scanLayout sourceEffects
  have enough : result.consumed+1≤fuel := by have h:=inputs.enough; omega
  obtain ⟨actions,s',m',w',run,state',memory',scanMemory',stored,nonzero,input',position,output,events,mutations,growth,globalsFrame,bytesFrame⟩:=
    read_precise_list_nil_correct env bounds b st result source closing s caller m w fuel steps dynamic
      inputs.state inputs.representation inputs.scanMemory inputs.queueBound enough
      inputs.instanceEq inputs.input inputs.valid inputs.noMutations inputs.outputRoom inputs.eventRoom frontier table heapBelow
  have hostFrame:=browser_run_reader_frame run
  have effects : ScanEffects w w' (st.eval.world.keys.take result.consumed) := by
    refine ⟨?_,?_,hostFrame.1,?_,mutations⟩
    · simpa only [AssemblyReader.scanRequests] using output
    · simpa only [AssemblyReader.scanEvents] using events
    · simpa only [List.length_take,Nat.min_eq_left sourceEffects.bound] using position
  have fuelEq : fuel-1-result.consumed=fuel-(1+result.consumed) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 result.consumed=steps+BitVec.ofNat 32 (1+result.consumed) := by
    rw [Nat.add_comm 1 result.consumed]; exact scan_steps_succ steps result.consumed
  refine ⟨actions,s',m',w',dynamic,result.consumed,?_,?_,memory',scanMemory',growth,sourceEffects,effects,input',globalsFrame,bytesFrame⟩
  · simpa only [runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_eq_ofNat] using run
  · simpa only [fuelEq,stepsEq] using state'

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_nil_simulation
