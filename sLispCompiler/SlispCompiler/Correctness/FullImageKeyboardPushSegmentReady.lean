import SlispCompiler.Correctness.FullImageKeyboardPushSegmentEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
/- Segment PUSH retires with actual RAM coherent control. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_push_segment_returned_ready (segment : SectorLisp.X86.Segment)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardPushSegmentReturned segment profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_keyboard_push_segment_returned_control segment profiles before
  have world : (fullImageKeyboardPushSegmentReturned segment profiles before).world=(fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.memory := by
    cases segment <;> rfl
  have inputs : (fullImageKeyboardPushSegmentReturned segment profiles before).inputs=before.inputs := by cases segment <;> rfl
  have trap : (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.flags.trap=before.bus.machine.arch.flags.trap := by
    obtain ⟨_,_,_,_,_,_,flags,_⟩ := fullImage_keyboard_push_segment_returned_frame segment profiles before
    exact congrArg (fun f : Flags => f.trap) flags
  exact ⟨world,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,
    by rw [inputs];exact pre.noIntr,trap.trans pre.noTrap,
    fullImage_keyboard_push_segment_returned_noGrant segment profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_push_segment_returned_decision segment profiles before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_ready
