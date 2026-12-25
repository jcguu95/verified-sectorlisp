import SlispCompiler.Correctness.FullImageAtomFalseReturnBiosEvents
import SlispCompiler.Correctness.FullImageAtomTruthReturnBiosEvents
import SlispCompiler.Correctness.FullImageBuiltinLowHeaderBiosEvents
import SectorLisp.X86.ApplyAtom

/- Every actual current first pointer; no supplied branch history.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_atom_tail_total_bios_events
    (world : SectorLisp.X86.BiosWorld) (testAuxiliary xorAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment first : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=367)
    (pointerWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first)
    (bounded : SectorLisp.X86.PtrInHeap semantic.eval.data.next first) (operatorWord : before.bus.machine.arch.regs .ax=50)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.atomTail4 testAuxiliary xorAuxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (AssemblyLisp.atomResult first) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  cases first with
  | atom symbol =>
    obtain ⟨final,events,run,cpu,core,bios,arch,result,returned,stack,common,loaded,words,quietFinal⟩ :=
      fullCompile_atom_true_tail_bios_events world testAuxiliary profiles haltProfile waitProfile compiled pre data entry
        pointerWord bounded operatorWord upper platform quiet
    have sign : (SectorLisp.X86.atomTail1 testAuxiliary before.bus.machine.arch).flags.sign=false :=
      SectorLisp.X86.atom_tail_pointer_sign (pointer:=.atom symbol) pre.representation.runtime.evaluation.heap.capacity
        bounded pointerWord testAuxiliary
    have canonical : final.bus.machine.arch=SectorLisp.X86.atomTail4 testAuxiliary xorAuxiliary before.bus.machine.arch := by
      rw [arch]
      simp only [SectorLisp.X86.atomTail4,SectorLisp.X86.atomTail3,sign,Bool.false_eq_true,ite_false,
        SectorLisp.X86.builtinSiteInstruction,SectorLisp.X86.RuntimeCore.execute]
    exact ⟨final,events,run,cpu,core,bios,canonical,result,returned,stack,common,loaded,words,quietFinal⟩
  | cell address =>
    exact fullCompile_atom_false_tail_bios_events world testAuxiliary xorAuxiliary profiles haltProfile waitProfile
      compiled pre data entry pointerWord bounded operatorWord upper platform quiet

theorem fullCompile_apply_atom_total_bios_events
    (effects : AssemblyLisp.PrimitiveEffects) (world : SectorLisp.X86.BiosWorld)
    (dispatchAuxiliary testAuxiliary xorAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment arguments first rest sourceEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (operatorWord : before.bus.machine.arch.regs .ax=50)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyLisp.Apply effects semantic.eval (.atom 50) arguments sourceEnvironment semantic.eval
      (AssemblyLisp.atomResult first) [] ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 10 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (AssemblyLisp.atomResult first) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  refine ⟨.atom (by decide) cell,?_⟩
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,arch1,ip1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_low_builtin_header_bios_events dispatchAuxiliary world profiles haltProfile waitProfile compiled pre data cell
      (symbol:=50) operatorWord (by decide) argumentWord entry platform quiet
  have entry1 : middle.bus.machine.arch.ip=367 := by simpa using ip1
  have operator1 : middle.bus.machine.arch.regs .ax=50 := (frame1.registers .ax (by decide)).trans operatorWord
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.registers .sp (by decide)];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,common2,data2,words2,quiet2⟩ :=
    fullCompile_atom_tail_total_bios_events world testAuxiliary xorAuxiliary profiles haltProfile waitProfile compiled common1 data1 entry1
      firstWord firstBound operator1 upper1 platform {quiet1 with inputs:=rfl}
  have arch : final.bus.machine.arch=SectorLisp.X86.applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before.bus.machine.arch := by
    rw [arch2,arch1];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Steps 10 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  refine ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,result2,?_,?_,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned2,frame1.registers .sp (by decide)];exact words1 _
  · rw [stack2,frame1.registers .sp (by decide)]
  · exact {quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}

end SlispCompiler.Correctness
