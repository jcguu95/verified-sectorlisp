import SlispCompiler.Correctness.FullImageRead22NulCacheViewEvents
import SlispCompiler.Correctness.FullImageRead22BufferGuardCacheViewEvents
import SlispCompiler.Correctness.FullImageGcFiveEventExecution
import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Four real label22 instructions establish the source token terminator.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_guard_nul_protected_cache_view_events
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
    (belowBoundary : (before.bus.machine.arch.regs .di).toNat<65532)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=4 ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x96]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨next,guard,events,nextFound,run0,length0,core0,bios0,ip0,condition,regs0,memory0,segments0,pre0,token0,words0,quiet0,keyboard0⟩ :=
    fullCompile_read22_buffer_guard_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep safe platform quiet
  obtain ⟨final,event,run1,cpu1,core1,bios1,canonical,ip1,regs1,segments1,flags1,pre1,token1,words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_read22_nul_cache_view_events world profiles haltProfile waitProfile compiled pre0 keyboard0 found ip0 token0
      (by rw [regs0];exact destination) (by rw [regs0];exact heapScratch) platform {quiet0 with inputs:=rfl}
  have ds : guard.bus.machine.arch.segments .ds=0x7c0 := pre0.representation.runtime.evaluation.heap.ds
  have below : (guard.bus.machine.arch.regs .di).toNat<65532 := by rw [regs0];exact belowBoundary
  have upperWord (offset : Word) (above : 65532≤offset.toNat) (bounded : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    rw [canonical,fullImage_token_terminate_upper_word ds (by omega) bounded]
    unfold SectorLisp.X86.loadWord
    rw [memory0,segments0]
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨final,events++[event],RunControl.steps_trans run0 (.next run1 (.refl _)),?_,
    fullImageGcArchitectureCore_steps_trans core0 (.succ core1 (.zero _)),bios,ip1,
    regs1.trans regs0,segments1.trans segments0,pre1,token1,?_,upperWord 0xfffe (by decide) (by decide),upperWord 0xfffc (by decide) (by decide),queue1,cursor1,{ready1 with inputs:=ready1.inputs.trans quiet0.inputs},keyboard1⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,length0]
  · intro offset bound;exact (words1 offset bound).trans (words0 offset)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_guard_nul_protected_cache_view_events
