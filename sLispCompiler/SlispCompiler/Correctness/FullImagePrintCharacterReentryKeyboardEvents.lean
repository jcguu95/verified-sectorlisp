import SlispCompiler.Correctness.FullImagePrintCharacterFreshCallKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintExecutionRouteBiosEvents

/- Actual character call and patched PRINT170/native reentry to atom174.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_character_reentry_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit (reserve+2))
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=167) (nativeReserve : 15904≤reserve+2)
    (siBound : (before.bus.machine.arch.regs .si).toNat<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 22 else 16)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 22 else 16)
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=174 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor := by
  obtain ⟨returned,events1,run1,core1,bios1,ip1,sp1,pair1,regs1,segments1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    fullCompile_print_character_fresh_call_keyboard_events world auxiliary profiles haltProfile waitProfile compiled pre data stub keyboard entry (by omega) platform quiet
  let after : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
  obtain ⟨target,final,events2,found,run2,cpu2,core2,bios2,ip2,regs2,segments2,memory2,pre2,data2,words2,quiet2⟩ :=
    fullCompile_print_execution_route_bios_events after testAuxiliary profiles haltProfile waitProfile compiled pre1 data1 nativeReserve ip1
      platform {quiet1 with inputs:=rfl}
  have si1 : returned.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := regs1 .si (by decide) (by decide) (by decide)
  have positive : decide (32768≤(returned.bus.machine.arch.regs .si).toNat)=false := by rw [si1];simp only [decide_eq_false_iff_not];omega
  simp only [positive,Bool.false_eq_true,ite_false] at bios2 ip2
  have bios : SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 22 else 16)
      before.bus.machine.arch final.bus.machine.arch world after
      ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
    have combined := SectorLisp.X86.bios_execution_append bios1 bios2
    by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
    · simpa only [ite_eq_left cr,List.append_nil] using combined
    · simpa only [ite_eq_right cr,List.append_nil] using combined
  refine ⟨final,_,RunControl.steps_trans run1 run2,SectorLisp.X86.bios_execution_steps bios,bios,ip2,?_,?_,?_,
    segments2.trans segments1,pre2,data2,stub1.memory_frame memory2,?_,{quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs},keyboard1.memory_frame memory2⟩
  · rw [regs2];exact sp1
  · rw [regs2];exact pair1
  · intro reg ax dx sp;exact (congrFun regs2 reg).trans (regs1 reg ax dx sp)
  · intro offset above bounded;exact (words2 offset).trans (words1 offset above bounded)
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_print_character_reentry_keyboard_events
