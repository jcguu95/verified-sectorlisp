import SlispCompiler.Correctness.FullImageListConsPreparationSourceEvents
import SlispCompiler.Correctness.FullImageReaderConsNativeOrdinaryBoundaryReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- The same302/239/240/native6 ordinary execution allocates source head/tail
   and returns its actual caller. Aided by Muse Spark and Codex. -/
theorem fullCompile_list_cons_ordinary_return
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {head tail : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=302)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (savedHead : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr head)
    (tailAx : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tail)
    (capacity : semantic.eval.data.next+1<8192)
    (headBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next head)
    (tailBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next tail)
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (heapSafe : (before.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 16 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 16 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image (AssemblyConcrete.runtimeAlloc semantic head tail) final.bus.machine.arch limit (reserve+4) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell semantic.eval.data.next) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨target,middle,firstEvents,found,firstRun,firstCore,firstBios,firstPre,firstKeyboard,firstIp,firstSp,
    firstAx,firstDi,firstMemory,firstSegments,_,firstRegs,firstWords,firstQuiet⟩ :=
    fullCompile_list_cons_preparation_source_events world profiles haltProfile waitProfile compiled pre keyboard entry upper platform quiet
  have spNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have boundary (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ds offset=
      SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    simp only [SectorLisp.X86.loadWord,firstMemory,firstSegments]
  have safe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat≤(middle.bus.machine.arch.regs .sp).toNat := by
    rw [boundary,spNat];omega
  have heap : (middle.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [boundary,firstRegs .cx (by decide) (by decide)];exact heapSafe
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastPre,lastKeyboard,lastIp,ax,_,sp,dx,bp,segments,words,lastHigh,lastQuiet⟩ :=
    fullCompile_reader_cons_native_ordinary_boundary_return world profiles haltProfile waitProfile compiled firstPre firstKeyboard capacity
      (firstDi.trans savedHead) (firstAx.trans tailAx) headBound tailBound found firstIp safe heap
      platform {firstQuiet with inputs:=rfl}
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [lastIp,firstSp,firstWords]
  have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
  simp only [List.append_nil] at bios
  exact ⟨final,firstEvents++lastEvents,RunControl.steps_trans firstRun lastRun,
    fullImageGcArchitectureCore_steps_trans firstCore lastCore,bios,
    by simpa only [Nat.add_assoc] using lastPre,lastKeyboard,ip,ax,
    by rw [sp,firstSp];simp only [BitVec.add_assoc];rfl,
    dx.trans (firstRegs .dx (by decide) (by decide)),bp.trans (firstRegs .bp (by decide) (by decide)),
    segments.trans firstSegments,fun offset bounded => (words offset bounded).trans (firstWords offset),
    (by intro offset high bounded;rw [lastHigh offset high bounded];simp only [SectorLisp.X86.loadWord,firstMemory,firstSegments]),
    {lastQuiet with inputs:=lastQuiet.inputs.trans firstQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_cons_ordinary_return
