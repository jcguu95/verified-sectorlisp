import SlispCompiler.Correctness.FullImageRead22RetCacheViewEvents
import SlispCompiler.Correctness.FullImageRead22GuardNulProtectedCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Six actual label22 instructions return the constructed NUL token to its caller.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_finish_protected_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (belowBoundary : (before.bus.machine.arch.regs .di).toNat<65532)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=6 ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨nul,events0,run0,length0,core0,bios0,ip0,regs0,segments0,pre0,token0,words0,buffer0,boundary0,queue0,cursor0,ready0,keyboard0⟩ :=
    fullCompile_read22_guard_nul_protected_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep
      destination heapScratch safe belowBoundary platform quiet
  obtain ⟨exchanged,event1,run1,cpu1,core1,bios1,canonical1,ip1,ax1,si1,sp1,di1,bp1,dl1,memory1,segments1,pre1,token1,words1,
      queue1,cursor1,ready1,keyboard1⟩ := fullCompile_read22_xchg_cache_view_events world profiles haltProfile waitProfile
      compiled pre0 keyboard0 found ip0 token0 queue0 cursor0 platform {ready0 with inputs:=rfl}
  obtain ⟨final,event2,run2,cpu2,core2,bios2,canonical2,ip2,sp2,regs2,memory2,segments2,pre2,token2,words2,quiet2,keyboard2⟩ :=
    fullCompile_read22_ret_cache_view_events world profiles haltProfile waitProfile compiled pre1 keyboard1 found ip1 token1
      queue1 cursor1 (by rw [sp1,regs0];exact upper) platform {ready1 with inputs:=rfl}
  have upperWord (offset : Word) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord nul.bus.machine.arch .ds offset := by
    unfold SectorLisp.X86.loadWord
    rw [memory2,segments2,memory1,segments1]
  have bios : SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios0 (SectorLisp.X86.bios_execution_append bios1 bios2)
  have saved : SectorLisp.X86.loadWord exchanged.bus.machine.arch .ss (exchanged.bus.machine.arch.regs .sp)=
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [sp1,words1,regs0]
    exact words0 _ (by omega)
  have dl2 : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg exchanged.bus.machine.arch .dl := by
    change BitVec.ofNat 8 ((final.bus.machine.arch.regs .dx).toNat/1)=_
    rw [regs2 .dx (by decide)];rfl
  have dl0 : SectorLisp.X86.readByteReg nul.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    unfold SectorLisp.X86.readByteReg;rw [regs0]
  exact ⟨final,events0++[event1,event2],RunControl.steps_trans run0 (.next run1 (.next run2 (.refl _))),
    by simp only [List.length_append,List.length_cons,List.length_nil,length0],
    fullImageGcArchitectureCore_steps_trans core0 (.succ core1 (.succ core2 (.zero _))),bios,ip2.trans saved,
    sp2.trans (congrArg (fun x : Word => x+2) (sp1.trans (congrFun regs0 .sp))),
    (regs2 .di (by decide)).trans (di1.trans (congrFun regs0 .di)),
    (regs2 .ax (by decide)).trans (ax1.trans (congrFun regs0 .si)),
    (regs2 .si (by decide)).trans (si1.trans (congrFun regs0 .ax)),
    (regs2 .bp (by decide)).trans (bp1.trans (congrFun regs0 .bp)),dl2.trans (dl1.trans dl0),
    segments2.trans (segments1.trans segments0),pre2,token2,(upperWord 0xfffe).trans buffer0,(upperWord 0xfffc).trans boundary0,
    by intro offset bound;exact (words2 offset).trans ((words1 offset).trans (words0 offset bound)),
    {quiet2 with inputs:=quiet2.inputs.trans (ready1.inputs.trans ready0.inputs)},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_finish_protected_cache_view_events
