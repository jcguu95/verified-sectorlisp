import SlispCompiler.Correctness.FullImagePutCharInterruptEvents
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu

/- Actual software INT151 retirement; interrupt entry is a separate lifecycle.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_put_char_interrupt_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch = fullImagePutCharInterruptArch immediate before.bus.machine.arch ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.prefetch = (fullImagePutCharInterruptConsumed queued before.bus.machine site).prefetch ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).world = before.bus.machine.arch.memory ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImagePutCharInterruptReturned,fullImagePutCharInterruptRetired,fullImagePutCharInterruptData,fullImagePutCharInterruptConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_put_char_interrupt_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.mode = .running ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).previousReset = before.previousReset ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).phase = before.phase ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.locked = false ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImagePutCharInterruptReturned queued profiles site immediate before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImagePutCharInterruptReturned,fullImagePutCharInterruptRetired,fullImagePutCharInterruptData,fullImagePutCharInterruptConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem fullImage_put_char_interrupt_returned_internal (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (vector : Byte) (before : InputControl.State Memory) :
    (fullImagePutCharInterruptReturned queued profiles site vector before).bus.machine.pending.internal=some vector := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImagePutCharInterruptReturned,fullImagePutCharInterruptRetired,fullImagePutCharInterruptData,fullImagePutCharInterruptConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullCompile_put_char_interrupt_retire_events
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=151)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before)
    (queue : before.bus.machine.prefetch.bytes=[0xcd]) (cursor : before.bus.machine.prefetch.nextOffset=152) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      final.bus.machine.arch.ip=153 ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.pending.internal=some 16 ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr=.enter (.internal 16) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=[0x3c] ∧ final.bus.machine.prefetch.nextOffset=154 ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      final.phase=.boundary ∧ final.bus.machine.mode=.running := by
  have window := fullCompile_print_body_originalWindow (offset:=151) (length:=3) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImagePutCharInterruptBytes 16 before.bus.machine 151 := by
    constructor
    · rw [pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let final := fullImagePutCharInterruptReturned true profiles 151 16 before
  have run := fullImage_put_char_interrupt_event_step true profiles haltProfile waitProfile bytes fixed (by decide)
    queue cursor (by simp) ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_put_char_interrupt_returned_frame profiles true 151 16 before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_put_char_interrupt_returned_control profiles true 151 16 before
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have internal := fullImage_put_char_interrupt_returned_internal profiles true 151 16 before
  have decision := InterruptControl.internal_priority final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr 16 internal
  have common := pre.readonly_control memory segments regs (congrArg (fun flags : Flags => flags.direction) flags)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member
    rw [memory];exact data offset byte member
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 152)=0x3c := by
    rw [fullImageFreshTripleWord,fullImageRam_read16_highByte,pre.codeSegment]
    have address : SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 152+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 153 := by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    rw [address];exact (window 2 (by decide)).trans (by decide)
  have finalQueue : final.bus.machine.prefetch.bytes=[0x3c] := by
    rw [prefetch];change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 152)]=[0x3c];rw [high]
  have finalCursor : final.bus.machine.prefetch.nextOffset=154 := by rw [prefetch];rfl
  exact ⟨final,_,run,by rw [ip,entry];rfl,regs,segments,memory,flags,internal,decision,common,loaded,finalQueue,finalCursor,world.trans memory.symm,inputs,phase.trans ready.boundary,running⟩

end SlispCompiler.Correctness
