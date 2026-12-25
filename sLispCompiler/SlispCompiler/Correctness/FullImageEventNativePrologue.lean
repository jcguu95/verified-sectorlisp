import SlispCompiler.Correctness.FullImageEventNativePrologueBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The three actual ordinary controller events share every intermediate state
   and RAM-derived prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullImage_native_prologue_events (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (loaded : NativeEntryBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : BitVec.ofNat 16 image.executionSegment=(0x2000 : Word))
    (bound : image.entry+9≤65536) (ip : before.bus.machine.arch.ip=BitVec.ofNat 16 image.entry)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=3 ∧ final.bus.machine.arch=nativeEntryAfterCall image before.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  have ready := quiet.toNativeReady
  let bx := fullImageNativeMoveBxReturned false profiles image.entry 2 before
  have bxRun := fullImage_native_move_bx_event_step false profiles haltProfile waitProfile
    (nativeEntry_move_bx_event_bytes loaded cs) (cs.trans fixed) (by omega)
    (by simpa using quiet.queue) (by simpa using quiet.cursor.trans ip)
    (by intro impossible;cases impossible) ready.owner platform ready.world ready.running
    ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have bxArch : bx.bus.machine.arch=nativeEntryAfterBx before.bus.machine.arch := by
    rw [fullImage_native_move_bx_returned_arch];rfl
  have bxReady0 := fullImage_native_move_bx_returned_ready false profiles image.entry 2 before ready
  have bxReady : FullImageNativeEventReady bx bx := {bxReady0 with inputs:=rfl}
  have bxLoaded : NativeEntryBytesLoaded image bx.bus.machine.arch := by
    rw [bxArch];exact nativeEntryBytesLoaded_afterBx loaded
  have bxCs : bx.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [bxArch];exact nativeEntryAfterBx_cs cs
  have nextAx : before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (image.entry+3)))=0xb8 :=
    (nativeEntry_move_ax_event_bytes loaded cs).1
  have bxQueue := fullImage_native_move_bx_returned_fresh_queue profiles before image.entry 2 0xb8
    (cs.trans fixed) (by omega) nextAx
  let queuedAx : Bool := decide (image.entry%2=0)
  have axQueue : bx.bus.machine.prefetch.bytes=if queuedAx then [0xb8] else [] := by
    simpa [bx,queuedAx] using bxQueue.1
  have axCursor : bx.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (image.entry+3+(if queuedAx then 1 else 0)) := by
    simpa [bx,queuedAx] using bxQueue.2
  have oddAx : queuedAx=true → (image.entry+3)%2=1 := by
    intro h;have even : image.entry%2=0 := of_decide_eq_true h;omega
  let ax := fullImageNativeMoveAxReturned queuedAx profiles (image.entry+3)
    (BitVec.ofNat 16 (pointerWord image.sourceRoot)) bx
  have axRun := fullImage_native_move_ax_event_step queuedAx profiles haltProfile waitProfile
    (nativeEntry_move_ax_event_bytes bxLoaded bxCs) (bxCs.trans fixed) (by omega)
    axQueue axCursor oddAx bxReady.owner platform bxReady.world bxReady.running bxReady.noReset
    bxReady.previousReset bxReady.boundary bxReady.idle bxReady.acknowledge bxReady.decision
  have axArch : ax.bus.machine.arch=nativeEntryAfterAx image before.bus.machine.arch := by
    rw [fullImage_native_move_ax_returned_arch,bxArch];rfl
  have axReady0 := fullImage_native_move_ax_returned_ready queuedAx profiles (image.entry+3)
    (BitVec.ofNat 16 (pointerWord image.sourceRoot)) bx bxReady
  have axReady : FullImageNativeEventReady ax ax := {axReady0 with inputs:=rfl}
  have axLoaded : NativeEntryBytesLoaded image ax.bus.machine.arch := by
    rw [axArch];exact nativeEntryBytesLoaded_afterAx loaded
  have axCs : ax.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [axArch];exact nativeEntryAfterAx_cs cs
  have nextCall : bx.bus.machine.arch.memory (SectorLisp.X86.physical
      (bx.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((image.entry+3)+3)))=0xe8 := by
    simpa only [Nat.add_assoc] using (nativeEntry_call_event_bytes bxLoaded bxCs).1
  have axQueue0 := fullImage_native_move_ax_returned_queue profiles queuedAx bx (image.entry+3)
    (BitVec.ofNat 16 (pointerWord image.sourceRoot)) 0xe8 (bxCs.trans fixed) (by omega) oddAx nextCall
  let queuedCall : Bool := decide ((image.entry+3)%2=0)
  have callQueue : ax.bus.machine.prefetch.bytes=if queuedCall then [0xe8] else [] := by
    simpa [queuedCall] using axQueue0.1
  have callCursor : ax.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (image.entry+6+(if queuedCall then 1 else 0)) := by
    simpa [queuedCall,Nat.add_assoc] using axQueue0.2
  have oddCall : queuedCall=true → (image.entry+6)%2=1 := by
    intro h;have even : (image.entry+3)%2=0 := of_decide_eq_true h;omega
  let final := fullImageNativeCallReturned queuedCall profiles (image.entry+6) 4 ax
  have callRun := fullImage_native_call_event_step queuedCall profiles haltProfile waitProfile
    (nativeEntry_call_event_bytes axLoaded axCs) (axCs.trans fixed) (by omega)
    callQueue callCursor oddCall axReady.owner platform axReady.world axReady.running axReady.noReset
    axReady.previousReset axReady.boundary axReady.idle axReady.acknowledge axReady.decision axReady.noGrant
  have finalArch : final.bus.machine.arch=nativeEntryAfterCall image before.bus.machine.arch := by
    rw [(fullImage_native_call_returned_frame queuedCall profiles (image.entry+6) 4 ax).1,axArch];rfl
  have returned := fullImage_native_call_returned_quiet queuedCall (image.entry+6) 4 profiles ax axReady
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    {returned with inputs := returned.inputs.trans (axReady0.inputs.trans bxReady0.inputs)}
  exact ⟨final,_,.next bxRun (.next axRun (.next callRun (.refl _))),rfl,finalArch,finalQuiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_prologue_events
