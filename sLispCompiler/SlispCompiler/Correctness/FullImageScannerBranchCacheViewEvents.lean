import SlispCompiler.Correctness.FullImageScannerBranchFrames
import SlispCompiler.Correctness.FullImageExecutionControlFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual scanner JBE and other branches preserve original BP resource view.
aided by Muse Spark and Codex. -/
theorem fullImage_scanner_branch_cache_view_events (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    {site : Nat} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {cache : Word} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (bytes : FullImageScannerBranchBytes displacement kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (kind.coreInstruction displacement) 2 before.bus.machine.arch ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      final.bus.machine.prefetch=(if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageScannerBranchArch displacement kind before.bus.machine.arch).ip}
        else (fullImageScannerBranchConsumed queued before.bus.machine site).prefetch) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageScannerBranchReturned displacement kind queued profiles site before
  have run := fullImage_scanner_branch_event_step displacement kind queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_scanner_branch_returned_core displacement kind queued profiles site before bytes entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_scanner_branch_returned_frame displacement kind queued profiles site before
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve := pre.readonly_control memory segments (congrArg (fun regs : SectorLisp.X86.Reg→Word => fun reg => if reg=SectorLisp.X86.Reg.bp then cache else regs reg) regs) (congrArg (fun flags : Flags => flags.direction) flags)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_scanner_branch_arch displacement _ _),common,
    fullImage_scanner_branch_returned_queue displacement kind queued profiles site before,words,fullImage_scanner_branch_returned_ready displacement kind queued profiles site before ready⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_scanner_branch_cache_view_events
