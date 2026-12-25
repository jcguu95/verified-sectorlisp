import SlispCompiler.Correctness.FullImageEvalIngressNilBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressSymbolBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Source-indexed return frame for mutual Eval/Evcon refinement. Execution
witnesses remain separate and must terminate at this exact event state. -/
structure FullImageEvalSourceReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (localEnvironment result : Ptr) : Prop where
  resultWord : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result
  resultBound : SectorLisp.X86.PtrInHeap output.eval.data.next result
  returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2
  common : FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment
  data : DataBytesLoaded image final.bus.machine.arch
  callerWords : ∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  quiet : FullImageGcRecursiveEventQuiet before final

/-- Every source atom derivation constructs actual execution from either
entry. Inversion of source Eval proves state/events unchanged; no machine
success is a premise, and symbol Assoc may have arbitrary depth. -/
theorem fullCompile_eval_atom_ingress_bios_events
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve symbol : Nat} {localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment output result observations)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image)) (nativeReserve : 15904≤reserve)
    (symbolBound : symbol<32768) (symbolWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      output=semantic ∧ observations=[] ∧ FullImageEvalSourceReturn image output before final limit reserve localEnvironment result := by
  cases source with
  | nil =>
    obtain ⟨final,dispatchCount,events,run,core,bios,observed,source,resultWord,returnIP,returnSP,regs,common,loaded,words,resumed⟩ :=
      fullCompile_eval_ingress_nil_bios_events ingress biosWorld reader printer auxiliary profiles haltProfile waitProfile
        compiled pre data entry nativeReserve symbolWord upper platform quiet
    exact ⟨final,_,events,run,core,bios,rfl,rfl,
      ⟨resultWord,by change 0<32768;decide,returnIP,returnSP,common,loaded,fun offset _ _ => words offset,resumed⟩⟩
  | symbol nonzero assoc =>
    obtain ⟨final,dispatchCount,misses,events,run,core,bios,observed,source,resultWord,resultBound,returnIP,returnSP,common,loaded,words,resumed⟩ :=
      fullCompile_eval_ingress_symbol_bios_events ingress biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled assoc
        pre data entry nativeReserve nonzero symbolBound symbolWord upper platform quiet
    exact ⟨final,_,events,run,core,bios,rfl,rfl,⟨resultWord,resultBound,returnIP,returnSP,common,loaded,fun offset _ _ => words offset,resumed⟩⟩

end SlispCompiler.Correctness
