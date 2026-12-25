import SectorLisp.X86.KeyboardAnyBodyKernelCheck
import SectorLisp.X86.KeyboardQueueRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardAnyCall
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardAnyBody
open FirmwareKeyboardQueueRam ContextualFirmwareDesignDraft FirmwareDirectionDraft

/-- All actual admitted keyboard calls retain whole-queue RAM compatibility.
The handler effects are proved for ANY first-IRET body; no choice of a canonical
service trace or endpoint is substituted for the supplied call. -/
theorem any_keyboard_call {before out : State} {world after : BiosWorld} {key : BiosKey} {count : Nat}
    (compatible : LoadedQueueCompatible before world) (forward : before.flags.direction=false)
    (call : AdmittedBiosCall FirmwareKeyboardProtectedMemory.SafePoint count before out world after (.keyboard key)) :
    count=27 ∧ LoadedQueueCompatible out after := by
  cases call with
  | run layout decoded valid body service vectorMatch abi frame =>
    change _=BitVec.ofNat 8 22 at vectorMatch
    cases vectorMatch
    have effects:=original_any_body_effects layout compatible.vector compatible.loaded forward _ body
    cases service with
    | keyboard key remaining available function result =>
      exact ⟨by rw [effects.1],queue_after_keyboard compatible available frame effects.2.2⟩

/-- Initial physical/RAM compatibility together with the interpreter's
forward string direction. Neither field mentions future machine behavior. -/
structure ReadyQueueCompatible (before : State) (world : BiosWorld) : Prop where
  queue : LoadedQueueCompatible before world
  direction : before.flags.direction=false

theorem ready_queue_cpu {before out : State} {world : BiosWorld}
    (compatible : ReadyQueueCompatible before world) (step : RuntimeCore.Step before out)
    (frame : OutsideInterpreterWriteFrame before out) : ReadyQueueCompatible out world :=
  ⟨queue_cpu compatible.queue frame,(runtime_step_direction step).trans compatible.direction⟩

theorem ready_queue_keyboard {before out : State} {world after : BiosWorld} {key : BiosKey} {count : Nat}
    (compatible : ReadyQueueCompatible before world)
    (call : AdmittedBiosCall FirmwareKeyboardProtectedMemory.SafePoint count before out world after (.keyboard key)) :
    count=27 ∧ ReadyQueueCompatible out after :=
  ⟨(any_keyboard_call compatible.queue compatible.direction call).1,
    (any_keyboard_call compatible.queue compatible.direction call).2,
    (admitted_call_direction call).trans compatible.direction⟩

theorem ready_queue_availability :
    FirmwareAdmittedKeyboardAvailabilityDraft.AdmittedKeyboardAvailability
      ReadyQueueCompatible FirmwareKeyboardProtectedMemory.SafePoint := by
  constructor
  intro before world code entry layout cs ds forward function nonempty compatible
  exact (FirmwareKeyboardOriginalAvailability.original_keyboard_availability
    (fun _ safe=>safe)).provide code entry layout cs ds forward function nonempty
    (queue_implies_head compatible.queue)

end SectorLisp.X86.FirmwareKeyboardAnyCall
#print axioms SectorLisp.X86.FirmwareKeyboardAnyCall.any_keyboard_call
#print axioms SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_cpu
#print axioms SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_keyboard
#print axioms SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_availability
