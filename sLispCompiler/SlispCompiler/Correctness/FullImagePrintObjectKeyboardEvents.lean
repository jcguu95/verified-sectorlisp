import SlispCompiler.Correctness.FullImagePrintMutualKeyboardRefinement

/- Complete actual patched170 PRINT for every finite source object budget.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_object_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {sourceReserve spare limit : Nat} {pointer : Ptr}
    {out : AssemblyPrinter.PrintRegisters} {requests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare))
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      pointer (SectorLisp.X86.printRegistersOf before.bus.machine.arch) out requests sourceReserve)
    (entry : before.bus.machine.arch.ip=170) (si : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImagePrintKeyboardBudgetResult image semantic before world out requests limit (15904+sourceReserve+spare)
      environment profiles haltProfile waitProfile keyboardCursor := by
  obtain ⟨target,routed,events0,found,run0,cpu0,core0,bios0,ip0,regs0,segments0,memory0,pre0,data0,words0,quiet0⟩ :=
    fullCompile_print_execution_route_bios_events world testAuxiliary profiles haltProfile waitProfile
      compiled pre data (by omega) entry platform quiet
  rw [si] at ip0
  have pair0 : SectorLisp.X86.printRegistersOf routed.bus.machine.arch=SectorLisp.X86.printRegistersOf before.bus.machine.arch := by
    simp only [SectorLisp.X86.printRegistersOf,regs0]
  have bodyCorrect := fullCompile_print_object_keyboard_body_refinement (limit:=limit) (environment:=environment) auxiliary testAuxiliary profiles haltProfile waitProfile compiled meaning
  obtain ⟨count,final,events1,run1,bios1,ip1,sp1,pair1,regs1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    bodyCorrect world routed spare keyboardCursor pre0 data0 (stub.memory_frame memory0) (keyboard.memory_frame memory0) ip0
      ((congrFun regs0 .si).trans si) pair0 platform {quiet0 with inputs:=rfl}
  have observed := SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨(5+(if decide (32768≤(before.bus.machine.arch.regs .si).toNat) then 2 else 3))+count,final,_,
    RunControl.steps_trans run0 run1,?_,?_,?_,pair1,
    fun reg ax dx si sp => (regs1 reg ax dx si sp).trans (congrFun regs0 reg),pre1,data1,stub1,?_,
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},keyboard1⟩
  · simpa only [List.nil_append] using observed
  · rw [ip1,regs0];exact words0 _
  · rw [sp1,regs0]
  · intro offset above bounded
    exact (words1 offset (by rw [regs0];exact above) bounded).trans (words0 offset)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_object_keyboard_events
