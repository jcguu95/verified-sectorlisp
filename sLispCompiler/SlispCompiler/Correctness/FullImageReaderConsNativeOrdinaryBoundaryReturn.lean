import SlispCompiler.Correctness.FullImageReaderConsGuardsSourceEvents
import SlispCompiler.Correctness.FullImageReaderConsSevenOrdinaryBoundaryReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
/- Actual ordinary native6 guards/allocation/runtime tail implement original
   runtimeAlloc and preserve the reader ABI. Aided by Muse Spark and Codex. -/
/-- The same thirteen ordinary instructions implement original runtimeAlloc,
with exact returned representation and the original caller32766 boundary. -/
theorem fullCompile_reader_cons_native_ordinary_boundary_return
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : Word}
    {head tail : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (capacity : semantic.eval.data.next+1<8192)
    (car : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr head)
    (cdr : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tail)
    (headBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next head)
    (tailBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next tail)
    (found : lookupLabel image.labels 6=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (heapSafe : (before.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 13 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image (AssemblyConcrete.runtimeAlloc semantic head tail) final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell semantic.eval.data.next) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,firstEvents,firstRun,firstCore,firstBios,firstPre,firstKeyboard,firstIp,firstRegs,firstSegments,
    firstMemory,firstWords,firstQuiet⟩ :=
    fullCompile_reader_cons_guards_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry
      stackSafe heapSafe platform quiet
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastPre,lastKeyboard,lastIp,ax,di,sp,dx,bp,segments,_,words,lastHigh,lastQuiet⟩ :=
    fullCompile_reader_cons_seven_ordinary_boundary_return world profiles haltProfile waitProfile compiled firstPre firstKeyboard
      capacity ((congrFun firstRegs .di).trans car) ((congrFun firstRegs .ax).trans cdr) headBound tailBound found firstIp
      platform {firstQuiet with inputs:=rfl}
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [lastIp,congrFun firstRegs .sp,firstWords]
  have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
  simp only [List.append_nil] at bios
  exact ⟨final,firstEvents++lastEvents,RunControl.steps_trans firstRun lastRun,
    fullImageGcArchitectureCore_steps_trans firstCore lastCore,bios,lastPre,lastKeyboard,ip,ax,di,
    sp.trans (congrArg (fun value : Word => value+2) (congrFun firstRegs .sp)),
    dx.trans (congrFun firstRegs .dx),bp.trans (congrFun firstRegs .bp),segments.trans firstSegments,
    fun offset bounded => (words offset bounded).trans (firstWords offset),
    (by intro offset high upper;rw [lastHigh offset high upper];simp only [SectorLisp.X86.loadWord,firstMemory,firstSegments]),
    {lastQuiet with inputs:=lastQuiet.inputs.trans firstQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_native_ordinary_boundary_return
