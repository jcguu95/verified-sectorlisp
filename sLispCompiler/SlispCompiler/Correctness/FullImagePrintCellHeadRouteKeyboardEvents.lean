import SlispCompiler.Correctness.FullImagePrintCellMarkerKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintExecutionRouteBiosEvents

/- Recursive head entry through actual marker BIOS and native PRINT routing.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_head_route_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=124)
    (covered : 6+childReserve≤reserve) (floor : 15902≤childReserve)
    (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution ((if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 17 else 11)+(5+(if decide (32768≤(SectorLisp.X86.encodePtr head).toNat) then 2 else 3)))
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if decide (32768≤(SectorLisp.X86.encodePtr head).toNat) then 122 else 174) ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .sp=(before.bus.machine.arch.regs .sp-2)-2 ∧
      (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=131 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (childReserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor := by
  obtain ⟨middle,events0,run0,bios0,ip0,si0,sp0,pair0,regs0,saved0,tail0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_cell_marker_keyboard_events world auxiliary profiles haltProfile waitProfile
      compiled pre keyboard stub data entry covered (by omega) dataLower cell pointerWord platform quiet
  let printedWorld : SectorLisp.X86.BiosWorld :=
    {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
  obtain ⟨target,final,events1,found,run1,cpu1,core1,bios1,ip1,regs1,segments1,memory1,pre1,data1,words1,quiet1⟩ :=
    fullCompile_print_execution_route_bios_events printedWorld testAuxiliary profiles haltProfile waitProfile
      compiled pre0 data0 (by omega) ip0 platform {quiet0 with inputs:=rfl}
  rw [si0] at bios1 ip1
  have bios := SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨final,_,RunControl.steps_trans run0 run1,?_,ip1,(congrFun regs1 .si).trans si0,
    (congrFun regs1 .sp).trans sp0,?_,
    fun reg ax dx si sp => (congrFun regs1 reg).trans (regs0 reg ax dx si sp),?_,?_,
    pre1,data1,stub0.memory_frame memory1,?_,{quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},keyboard0.memory_frame memory1⟩
  · simpa only [List.append_nil] using bios
  · rw [congrFun regs1 .ax,congrFun regs1 .dx];exact pair0
  · rw [congrFun regs1 .sp];exact (words1 _).trans saved0
  · rw [congrFun regs1 .sp];exact (words1 _).trans tail0
  · intro offset above bounded;exact (words1 offset).trans (words0 offset above bounded)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_head_route_keyboard_events
