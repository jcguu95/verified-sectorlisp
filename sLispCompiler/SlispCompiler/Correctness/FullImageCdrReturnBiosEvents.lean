import SlispCompiler.Correctness.FullImageCdrAdvanceBiosEvents
import SlispCompiler.Correctness.FullImageCarReturnBiosEvents

/- Source CDR uses current DS pointer+2 after real arbitrary ES SCASW.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_cdr_return_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment pointer other result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=384)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (other,result))
    (pointerWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr pointer)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.cdrRun before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨run1,cpu1,core1,arch1,common1,data1,words1,quiet1⟩ :=
    fullCompile_cdr_advance_bios_events profiles haltProfile waitProfile compiled pre data entry platform quiet
  let middle := fullImageAssocScasReturned profiles before
  have sourceWords := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have valueWord : SectorLisp.X86.loadWord middle.bus.machine.arch .ds (middle.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result := by
    rw [arch1]
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di+SectorLisp.X86.stringDelta before.bus.machine.arch 2)=_
    simp only [SectorLisp.X86.stringDelta,pre.direction,Bool.false_eq_true,ite_false]
    rw [pointerWord];exact sourceWords.2.2
  have sp1 : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch1];rfl
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp1];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,memory2,segments2,common2,data2,words2,quiet2⟩ :=
    fullCompile_car_return_bios_events world true profiles haltProfile waitProfile compiled common1 data1 quiet1.entry valueWord
      quiet1.queue (by rw [quiet1.cursor];rfl) upper1 platform {quiet1.toNativeReady with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 cpu2
  have arch : final.bus.machine.arch=SectorLisp.X86.cdrRun before.bus.machine.arch := by rw [arch2,arch1];rfl
  refine ⟨final,_,RunControl.Steps.next run1 run2,cpu,.succ core1 core2,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,result2,sourceWords.1.2,?_,?_,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned2,sp1];exact words1 _
  · rw [stack2,sp1]
  · exact {quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}
end SlispCompiler.Correctness
