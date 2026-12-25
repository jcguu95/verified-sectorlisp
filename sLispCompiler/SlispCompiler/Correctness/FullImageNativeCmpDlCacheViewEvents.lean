import SlispCompiler.Correctness.FullImageNativeCmpDlFrames
import SlispCompiler.Correctness.FullImageNativeCmpDlCore
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
import SlispCompiler.Correctness.FullImageExecutionControlFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual three-byte CMP DL preserve the original BP source cache view.
aided by Muse Spark and Codex. -/
theorem fullImage_native_cmp_dl_cache_view_events (queued : Bool) {site : Nat} {immediate : Byte}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {cache : Word} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (bytes : FullImageNativeCmpDlBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x80] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.aluByte .cmp .dl (.immediate immediate))))) 3 before.bus.machine.arch ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      final.bus.machine.prefetch=(fullImageNativeCmpDlConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeCmpDlReturned queued profiles site immediate before
  have run := fullImage_native_cmp_dl_event_step (immediate:=immediate) queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_cmp_dl_returned_core queued profiles site immediate before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_dl_returned_frame profiles queued site immediate before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve := pre.readonly_register_frame memory segments
    (by change final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx;rw [regs]) rfl
    (by change final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp;rw [regs])
    (by change final.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx;rw [regs]) direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_cmp_dl_arch _ _),common,prefetch,words,
    fullImage_native_cmp_dl_returned_ready queued profiles site immediate before ready⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_cmp_dl_cache_view_events
