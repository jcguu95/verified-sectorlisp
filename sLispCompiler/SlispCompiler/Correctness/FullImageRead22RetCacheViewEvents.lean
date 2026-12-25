import SlispCompiler.Correctness.FullImageRead22XchgCacheViewEvents
import SlispCompiler.Correctness.FullImageRuntimeRetCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The actual compiled C3 returns using live SS RAM and restores reserve2.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_ret_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+15))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if target%2=0 then [0xc3] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+15+(if target%2=0 then 1 else 0)))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  obtain ⟨bound,loaded⟩ := fullCompile_read22_nul_code compiled pre.nativeCode cs found
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0xc3 := by
    rw [entry];simpa [Nat.add_assoc] using loaded 3 (0xc3 : Byte) (by decide)
  have actualQueue : before.bus.machine.prefetch.bytes=if decide (target%2=0) then [0xc3] else [] := by simpa using queue
  have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if decide (target%2=0) then 1 else 0) := by
    rw [entry]
    by_cases even : target%2=0
    · have actualNext : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+15+1) := by simpa only [even,ite_true] using next
      simpa [even] using actualNext.trans (BitVec.ofNat_add_ofNat (target+15) 1).symm
    · simpa [even] using next
  obtain ⟨final,event,run,core,cpu,bios,canonical,ip,sp,regs,resources,words,quiet⟩ :=
    fullImage_runtime_ret_cache_view_events world (decide (target%2=0)) profiles haltProfile waitProfile
      pre opcode actualQueue cursor upper platform ready
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [canonical];rfl
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [canonical];rfl
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    rw [canonical];exact ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
  exact ⟨final,event,run,cpu,core,bios,canonical,ip,sp,regs,memory,segments,resources,tokenFinal,words,quiet,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_ret_cache_view_events
