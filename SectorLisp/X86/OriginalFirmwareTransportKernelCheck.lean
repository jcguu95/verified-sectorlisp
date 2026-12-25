import SectorLisp.X86.KeyboardAnyCallKernelCheck
import SectorLisp.X86.AdmittedPrintOriginalResourceKernelCheck

namespace SectorLisp.X86.FirmwareOriginalTransport
open FirmwareKeyboardAnyCall FirmwareKeyboardQueueRam FirmwareKeyboardProtectedMemory
open FirmwareCompatibleInstanceDraft FirmwareAdmittedTransportDraft
open FirmwareBoundaryDraft ContextualFirmwareDesignDraft FirmwareDirectionDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedKeyboardAvailabilityDraft
open FirmwareAdmittedTeletypeAvailabilityDraft

/-- Physical vector/handler and queue RAM conditions for the established
keyboard handler and existing IRET-only PRINT profile. No future execution or
Lisp result occurs. This profile is not a claim about a physical display BIOS. -/
structure OriginalCompatible (before : State) (world : BiosWorld) : Prop where
  keyboard : ReadyQueueCompatible before world
  print : PrintCompatible before world

theorem print_safe_frame {before out : State} {world after : BiosWorld}
    (compatible : PrintCompatible before world) (frame : FirmwareByteFrame SafePoint before out) :
    PrintCompatible out after := by
  apply print_compatible_of_protected_frame compatible
  intro point member
  rcases member with same | same | same | same | same <;> subst point
  all_goals exact frame _ (by unfold SafePoint;decide)

theorem teletype_queue {before out : State} {world after : BiosWorld} {request : TeletypeRequest} {count : Nat}
    (compatible : OriginalCompatible before world)
    (call : AdmittedBiosCall SafePoint count before out world after (.teletype request)) :
    count=2 ∧ ReadyQueueCompatible out after := by
  have direction:=(admitted_call_direction call).trans compatible.keyboard.direction
  cases call with
  | @run before exited world after event vector image firmwareCount layout decoded valid body service vectorMatch abi frame =>
    change _=BitVec.ofNat 8 16 at vectorMatch
    cases vectorMatch
    have boundary:=outer_boundary_here (compatible_interrupt_decode layout compatible.print image)
    cases body with
    | zero entered stopped =>
      have outside : OutsideInterpreterWriteFrame before
          (iretData (interruptData before (BitVec.ofNat 8 16) 2 image)) := by
        intro point member
        apply interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image
        rcases member with low | high
        · exact Or.inl (by have lower:=layout.lower;omega)
        · exact Or.inr (by have upper:=layout.upper;omega)
      have queue:=queue_cpu compatible.keyboard.queue outside
      cases service with
      | teletype function => exact ⟨rfl,⟨queue.vector,queue.loaded,queue.queue⟩,direction⟩
    | succ active step tail => exact False.elim (active boundary)

/-- Complete CPU and service transport over the SAME admitted calls,
including all AF choices and both observed BIOS event kinds. -/
theorem original_transport : AdmittedCompatibleTransport OriginalCompatible SafePoint := by
  refine ⟨?_,?_,?_⟩
  · intro point safe
    rcases safe with low | high
    · exact Or.inl low
    · exact Or.inr (by omega)
  · intro before out world compatible step frame
    exact ⟨ready_queue_cpu compatible.keyboard step frame,
      print_compatible_guarded_transport.cpu compatible.print step frame⟩
  · intro count before out world after event compatible call
    have print : PrintCompatible out after := by
      cases call with
      | run layout decoded valid body service vectorMatch abi frame =>
        exact print_safe_frame compatible.print frame
    cases event with
    | keyboard key => exact ⟨(ready_queue_keyboard compatible.keyboard call).2,print⟩
    | teletype request => exact ⟨(teletype_queue compatible call).2,print⟩

theorem original_keyboard_availability : AdmittedKeyboardAvailability OriginalCompatible SafePoint := by
  constructor
  intro before world code entry layout cs ds forward function nonempty compatible
  exact ready_queue_availability.provide code entry layout cs ds forward function nonempty compatible.keyboard

theorem original_teletype_availability : AdmittedTeletypeAvailability OriginalCompatible SafePoint := by
  constructor
  intro before world code entry layout cs function compatible
  let image:=encodeFlags before.flags
  let entered:=interruptData before (BitVec.ofNat 8 16) 2 image
  have valid : FlagsImage before.flags image:=flags_encode_decode before.flags
  have decoded:=compatible_interrupt_decode layout compatible.print image
  have body : FirstIretFirmwareBody 0 entered entered:=.zero entered (outer_boundary_here decoded)
  have saved : loadWord entered .ss (entered.regs .sp+4)=image := by
    rw [show (4 : Word)=BitVec.ofNat 16 4 from by decide]
    exact (interrupt_saved_words layout (BitVec.ofNat 8 16) 2 image).2.2
  have abi : PutCharFirmwareFrame before entered image := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    · intro reg apart;rfl
    · intro segment apart
      change (if segment=.cs then _ else before.segments segment)=before.segments segment
      rw [ite_eq_right apart]
    · rw [saved];exact congrArg Flags.direction valid
    · rw [saved];exact congrArg Flags.interrupt valid
    · rw [saved];exact congrArg Flags.trap valid
    · intro point member;rfl
  have frame : FirmwareByteFrame SafePoint before (iretData entered) := by
    intro point safe
    apply interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image
    rcases safe with low | high
    · exact Or.inl (by have lower:=layout.lower;omega)
    · exact Or.inr (by have upper:=layout.upper;omega)
  exact ⟨⟨image,0,entered,{world with teletype:=world.teletype++[teletypeRequest entered]},
    teletypeRequest entered,valid,body,.teletype world function,abi,frame⟩⟩

end SectorLisp.X86.FirmwareOriginalTransport
#print axioms SectorLisp.X86.FirmwareOriginalTransport.teletype_queue
#print axioms SectorLisp.X86.FirmwareOriginalTransport.original_transport
#print axioms SectorLisp.X86.FirmwareOriginalTransport.original_keyboard_availability
#print axioms SectorLisp.X86.FirmwareOriginalTransport.original_teletype_availability
