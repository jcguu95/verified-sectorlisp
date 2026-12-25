import SlispCompiler.Correctness.FullImageGcEventQuiet
import SlispCompiler.Correctness.FullImageGcStoppedCopyRefinement
import SlispCompiler.Correctness.FullImageFreshGcChildRepresentation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- One returned state carries the actual event execution and the owned
architecture/source post. No independent successful endpoint is supplied. -/
structure FullImageGcRecursiveEventPost (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before final : InputControl.State Memory) (src initialHeap h : Heap)
    (mark base initialNext finalNext steps : Nat) (inputRoot outputRoot : Ptr)
    (events : List RunControl.Event) : Prop where
  execution : RunControl.Steps environment profiles haltProfile waitProfile
    (.ordinary before) events (.ordinary final)
  owned : FullImageGcRecursiveOwnedPost image before.bus.machine.arch
    final.bus.machine.arch h mark base initialNext finalNext steps outputRoot
  collect : Collect src mark initialHeap inputRoot h outputRoot
  quiet : FullImageGcRecursiveEventQuiet before final

/-- The event-owned post recovers every caller-owned word from the same
outside-byte frame used by the recursive source proof. -/
theorem FullImageGcRecursiveEventPost.callerWord
    {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile}
    {waitProfile : InputControl.WaitResumeProfile} {before final : InputControl.State Memory}
    {src initialHeap h : Heap} {mark base initialNext finalNext steps : Nat}
    {inputRoot outputRoot : Ptr} {events : List RunControl.Event}
    (post : FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
      before final src initialHeap h mark base initialNext finalNext steps inputRoot outputRoot events)
    (stackSegment : before.bus.machine.arch.segments .ss = 0x7c0)
    {offset : Word} (above : (before.bus.machine.arch.regs .sp).toNat ≤ offset.toNat)
    (below : offset.toNat + 1 < 32768) :
    SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
  post.owned.post.callerWord stackSegment above below

end SlispCompiler.Correctness
