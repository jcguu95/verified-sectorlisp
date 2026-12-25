import SlispCompiler.Correctness.FullImageNativeSourceLiveCdrBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourcePopBiosEvents
import SlispCompiler.Correctness.FullImageQueuedPopSiEvents
import SlispCompiler.Correctness.FullImageNativeMoveAxQueue

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_ax_live_execution (queued : Bool) {site : Nat} {immediate : Word}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeMoveAxBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.moveWordImmediate .ax immediate) 3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(fullImageNativeMoveAxConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeMoveAxReturned queued profiles site immediate before
  have run := fullImage_native_move_ax_event_step queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_move_ax_returned_core queued profiles site immediate before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_move_ax_returned_frame profiles queued site immediate before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl)
    (by rw [regs];rfl) (by rw [regs];rfl) direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_move_ax_arch _ _),common,memory,segments,prefetch,words,
    fullImage_native_move_ax_returned_ready queued profiles site immediate before ready⟩


theorem fullImage_native_fresh_single_queue (machine : Machine) (site : Nat) (opcode : Byte)
    (fixed : machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+1)))=opcode) :
    (fullImageRetFreshConsumed machine).prefetch.bytes=(if site%2=0 then [opcode] else []) ∧
    (fullImageRetFreshConsumed machine).prefetch.nextOffset=
      BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) := by
  have alignment : (PrefetchBus.target machine).aligned=decide (site%2=0) := by
    rw [PrefetchBus.target,next]
    exact fullImageCode_alignment machine site fixed (by omega)
  have high : BusAccess.highByte (fullImageRetCodeWord machine)=opcode := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,next]
    exact (fullImageCode_word_bytes machine site fixed bound).2.trans nextByte
  by_cases even : site%2=0
  · simp only [fullImageRetFreshConsumed,alignment,even,decide_true,ite_true,high,next]
    constructor
    · first | rfl | trivial
    · exact BitVec.ofNat_add_ofNat site 2
  · simp only [fullImageRetFreshConsumed,alignment,even,decide_false,ite_false,next,Nat.add_zero]
    constructor
    · first | rfl | trivial
    · exact BitVec.ofNat_add_ofNat site 1

theorem fullCompile_native_source_pop_fresh_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+36))
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
      final.bus.machine.prefetch.nextOffset=(fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset := by
  obtain ⟨head,tail,cell,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5e := by
    have byte := popped 0 (BitVec.ofNat 8 0x5e) (by decide)
    simpa [fullImageRetCodeAddress,next,pre.codeSegment,entry] using byte
  let final := fullImageFreshPopSiReturned profiles before
  have run := fullImage_fresh_pop_si_event_step profiles haltProfile waitProfile queue opcode ready.owner platform ready.world ready.running
    ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    nativeSourceSi_pop_cpu popped pre.codeSegment entry
  have core := fullImage_fresh_pop_si_returned_core profiles before next opcode
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] := .cpu cpu (.zero _ world)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment := pre.pop_si_restore upper
  have frame := fullImage_fresh_pop_si_returned_frame profiles before
  have control := fullImage_fresh_pop_si_returned_control profiles before
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) := by
    rw [frame.2.2.2.2.2.2.2,entry];exact BitVec.ofNat_add_ofNat (site+36) 1
  have quiet : FullImageNativeEventReady before final :=
    ⟨frame.2.2.2.2.2.1.symm,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
      control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
      control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
      (congrArg (fun f => f.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
      fullImage_fresh_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,rfl,ip,rfl,frame.2.2.1,common,fun _ => rfl,quiet,frame.1,frame.2.1⟩

theorem fullCompile_native_source_pop_queued_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+36))
    (queue : before.bus.machine.prefetch.bytes=[0x5e]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[] ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37) := by
  obtain ⟨head,tail,cell,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  let final := fullImageQueuedPopSiReturned profiles before
  have run := fullImage_queued_pop_si_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world ready.running
    ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    nativeSourceSi_pop_cpu popped pre.codeSegment entry
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e := by
    rw [pre.codeSegment,entry]
    exact popped 0 0x5e (by decide)
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 94 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.pop .si)))),1) := by rw [fetched];rfl
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨.base (.base (.base (.core (.pop .si)))),1,decoded,.base false (.base (.base (.core (.pop .si)))) 1 before.bus.machine.arch⟩
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] := .cpu cpu (.zero _ world)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment := pre.pop_si_restore upper
  have frame := fullImage_queued_pop_si_returned_frame profiles before
  have control := fullImage_queued_pop_si_returned_control profiles before
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) := by
    rw [frame.2.2.2.2.2.2.2,entry];exact BitVec.ofNat_add_ofNat (site+36) 1
  have quiet : FullImageNativeEventReady before final :=
    ⟨frame.2.2.2.2.2.1.symm,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
      control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
      control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
      (congrArg (fun f => f.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
      fullImage_queued_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_queued_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,rfl,ip,rfl,frame.2.2.1,common,fun _ => rfl,quiet,frame.1,frame.2.1.trans next⟩

/-- The actual compiler POP accepts either its real retained opcode or a fresh
refill. It returns the consumed queue instead of requiring a fresh successor. -/
theorem fullCompile_native_source_pop_live_bios_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+36))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x5e] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+36+(if queued then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if queued then [] else (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes) ∧
      final.bus.machine.prefetch.nextOffset=(if queued then BitVec.ofNat 16 (site+37) else (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset) := by
  cases queued
  · exact fullCompile_native_source_pop_fresh_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre upper
      found entry queue (next.trans entry.symm) platform ready
  · exact fullCompile_native_source_pop_queued_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre upper
      found entry queue (by simpa [Nat.add_assoc] using next) platform ready

/-- Actual source-pointer MOV and uniform POP reach the body at+37, release
reserve2 and restore the real saved SI. Both successor queues come from RAM. -/
theorem fullCompile_native_source_move_pop_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+33))
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceMovePop node before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=1 then [] else
        [before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+37)))]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if site%2=1 then 0 else 1)) := by
  obtain ⟨head,tail,cell,bound,loaded,movedCode,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  let pointer := 32768+4*node
  have low : BusAccess.lowByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
  have high : BusAccess.highByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer/256%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
  have bytes : FullImageNativeMoveAxBytes before.bus.machine (site+33) (BitVec.ofNat 16 pointer) := by
    unfold FullImageNativeMoveAxBytes;rw [pre.codeSegment]
    exact ⟨movedCode 0 0xb8 (by simp [wordBytes]),
      (movedCode 1 (BitVec.ofNat 8 (pointer%256)) (by simp [wordBytes,pointer])).trans low.symm,
      (movedCode 2 (BitVec.ofNat 8 (pointer/256%256)) (by simp [wordBytes,pointer])).trans high.symm⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have popByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+33)+3)))=0x5e := by
    rw [pre.codeSegment];exact popped 0 0x5e (by decide)
  have natural := fullImage_native_move_ax_fresh_queue before.bus.machine (site+33) 0x5e fixed (by omega) popByte
  obtain ⟨moved,moveEvent,moveRun,moveCore,moveArch,moveCommon,moveMemory,moveSegments,movePrefetch,moveWords,moveQuiet⟩ :=
    fullImage_native_move_ax_live_execution false profiles haltProfile waitProfile pre bytes fixed (by omega) entry queue
      (next.trans entry) (by intro h;cases h) platform ready
  have moveCPU : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch moved.bus.machine.arch := by
    rw [moveArch];exact nativeSourcePointer_move_cpu movedCode pre.codeSegment entry
  have moveIP : moved.bus.machine.arch.ip=BitVec.ofNat 16 (site+36) := by
    rw [moveArch];change before.bus.machine.arch.ip+3=_;rw [entry];exact BitVec.ofNat_add_ofNat (site+33) 3
  let queued : Bool := decide ((site+33)%2=0)
  have popQueue : moved.bus.machine.prefetch.bytes=if queued then [0x5e] else [] := by rw [movePrefetch,natural.1];simp [queued]
  have popCursor : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+36+(if queued then 1 else 0)) := by
    rw [movePrefetch,natural.2];simp only [show site+33+3=site+36 by omega];simp [queued]
  have moveUpper : (moved.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [moveArch];exact upper
  have movedReady : FullImageNativeEventReady moved moved := {moveQuiet with inputs:=rfl}
  obtain ⟨final,popEvent,popRun,popCPU,popCore,popBios,popArch,ip,si,sp,common,words,quiet,popBytes,popNext⟩ :=
    fullCompile_native_source_pop_live_bios_events queued world profiles haltProfile waitProfile compiled nodeBound moveCommon moveUpper
      found moveIP popQueue popCursor platform movedReady
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ moveCPU (.succ popCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ moveCore (.succ popCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceMovePop node before.bus.machine.arch := by rw [popArch,moveArch];rfl
  have ax : final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*node) := by rw [arch];rfl
  have finalSI : final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [si,show moved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp by rw [moveArch];rfl,moveWords]
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [sp,moveArch];rfl
  have parity : (site+33)%2=0 ↔ site%2=1 := by omega
  let opcode := before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+37)))
  have finalBytes : final.bus.machine.prefetch.bytes=if site%2=1 then [] else [opcode] := by
    rw [popBytes]
    by_cases odd : site%2=1
    · have even : (site+33)%2=0 := parity.mpr odd
      simp [queued,even,odd]
    · have uneven : (site+33)%2≠0 := fun h => odd (parity.mp h)
      have popEven : (site+36)%2=0 := by omega
      have fixedMoved : moved.bus.machine.arch.segments .cs=0x2000 := (congrFun moveSegments .cs).trans fixed
      have actualByte : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((site+36)+1)))=opcode := by
        rw [moveMemory,moveSegments]
      have fetched := fullImage_native_fresh_single_queue moved.bus.machine (site+36) opcode fixedMoved (by omega)
        (by simpa [queued,uneven] using popCursor) actualByte
      simp only [queued,uneven,decide_false,Bool.false_eq_true,ite_false,odd,fetched.1,popEven,ite_true]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if site%2=1 then 0 else 1)) := by
    rw [popNext]
    by_cases odd : site%2=1
    · have even : (site+33)%2=0 := parity.mpr odd
      simp [queued,even,odd]
    · have uneven : (site+33)%2≠0 := fun h => odd (parity.mp h)
      have popEven : (site+36)%2=0 := by omega
      have fixedMoved : moved.bus.machine.arch.segments .cs=0x2000 := (congrFun moveSegments .cs).trans fixed
      have actualByte : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((site+36)+1)))=opcode := by
        rw [moveMemory,moveSegments]
      have fetched := fullImage_native_fresh_single_queue moved.bus.machine (site+36) opcode fixedMoved (by omega)
        (by simpa [queued,uneven] using popCursor) actualByte
      simp only [queued,uneven,decide_false,Bool.false_eq_true,ite_false,odd,fetched.2,popEven,ite_true]
  exact ⟨final,_,.next moveRun (.next popRun (.refl _)),cpu,core,SectorLisp.X86.bios_execution_base_steps cpu world,
    arch,ip,ax,finalSI,finalSP,common,fun offset => (words offset).trans (moveWords offset),moveQuiet.trans quiet,finalBytes,finalCursor⟩

end SlispCompiler.Correctness
