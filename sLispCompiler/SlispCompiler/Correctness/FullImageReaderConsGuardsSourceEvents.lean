import SlispCompiler.Correctness.FullImageReaderGuard3LiveEvents
import SlispCompiler.Correctness.FullImageReaderConsHeapGuard3SourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
/- Six actual native6 guard instructions preserve reader resources and
   pending/cache, with live stack/heap bounds. Aided by Muse Spark and Codex. -/
private theorem reader_cons_guard_setReg_self (st : SectorLisp.X86.State) :
    SectorLisp.X86.setReg st .bp (st.regs .bp)=st := by
  have same : (fun r => if r=SectorLisp.X86.Reg.bp then st.regs .bp else st.regs r)=st.regs := by
    funext r;by_cases eq : r=.bp <;> simp [eq]
  simp only [SectorLisp.X86.setReg,same]

/-- Actual fresh stack and heap guards reach allocation entry without
DataBytesLoaded or a callee-success premise. -/
theorem fullCompile_reader_cons_guards_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (heapSafe : (before.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+24) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨base,bytes⟩ := fullCompile_reader_cons_stack_guard_bytes compiled found
  obtain ⟨middle,firstEvents,firstRun,_,_,firstCore,firstBios,firstPre,firstIp,firstRegs,firstSegments,firstMemory,
    firstWords,firstQuiet,firstKeyboard⟩ :=
    fullImage_reader_guard3_live_events (cache:=before.bus.machine.arch.regs .bp) world profiles haltProfile waitProfile compiled
      (by rw [reader_cons_guard_setReg_self];exact pre) keyboard ⟨base,bytes⟩ entry stackSafe platform quiet
  rw [←congrFun firstRegs .bp,reader_cons_guard_setReg_self] at firstPre
  have safe : (middle.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    simpa only [SectorLisp.X86.loadWord,firstRegs,firstMemory,firstSegments] using heapSafe
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastPre,lastKeyboard,lastIp,lastRegs,lastSegments,lastMemory,lastWords,lastQuiet⟩ :=
    fullCompile_reader_cons_heap_guard3_source_events profiles haltProfile waitProfile compiled firstPre world firstKeyboard safe
      found rfl firstIp platform {firstQuiet with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
  simp only [List.append_nil] at bios
  exact ⟨final,firstEvents++lastEvents,RunControl.steps_trans firstRun lastRun,
    fullImageGcArchitectureCore_steps_trans firstCore lastCore,bios,lastPre,lastKeyboard,
    by simpa only [Nat.add_assoc] using lastIp,lastRegs.trans firstRegs,lastSegments.trans firstSegments,
    lastMemory.trans firstMemory,fun offset => (lastWords offset).trans (firstWords offset),
    {lastQuiet with inputs:=lastQuiet.inputs.trans firstQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_guards_source_events
