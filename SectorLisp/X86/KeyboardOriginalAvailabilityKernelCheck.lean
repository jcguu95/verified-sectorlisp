import SectorLisp.X86.KeyboardOriginalProtectedAbiKernelCheck
import SectorLisp.X86.KeyboardOriginalServiceKernelCheck
import SectorLisp.X86.AdmittedReaderFirstCurrentKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardOriginalAvailability
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardProtectedMemory
open FirmwareKeyboardOriginalProtectedAbi FirmwareKeyboardOriginalService
open ContextualFirmwareDesignDraft FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedKeyboardAvailabilityDraft

/-- Initial physical handler/vector and current queue-head RAM compatibility.
This predicate contains no future CPU state, service trace or Lisp result. -/
structure LoadedKeyboardCompatible (before : State) (world : BiosWorld) : Prop where
  vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory
  loaded : HandlerCodeLoaded before.memory
  first : ∀ key remaining,world.keys=key::remaining → FirstKeyInRam before key

/-- Construct the actual original handler, independent ABI, queue service and
protected memory required by the existing main-theorem witness. The canonical
flag image is an allowed model witness, not a statement about reserved physical
CPU flag bits. All initialized RAM/queue and firmware conditions are explicit. -/
theorem original_witness_exists {Protected : Address → Prop}
    (within : ∀ point,Protected point → SafePoint point) {before : State}
    (layout : InterruptLayout before)
    (vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory)
    (loaded : HandlerCodeLoaded before.memory) (cs : before.segments .cs=0x7c0)
    (ds : before.segments .ds=0x7c0) (entry : before.ip=98) (forward : before.flags.direction=false)
    (world : BiosWorld) (key : BiosKey) (remaining : List BiosKey) (available : world.keys=key::remaining)
    (function : readByteReg before .ah=0) (memory : FirstKeyInRam before key) :
    Nonempty (AdmittedKeyboardFirmwareWitness Protected before world) := by
  let image:=encodeFlags before.flags
  have valid : FlagsImage before.flags image:=flags_encode_decode before.flags
  obtain ⟨exited,body,abi,privateKey,keyOrigin,memoryFrame⟩:=original_protected_abi_exists
    layout vector loaded cs ds entry forward image valid
  have service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image)
      exited world {world with keys:=remaining} (.keyboard key) :=
    .keyboard world key remaining available function (keyOrigin.trans memory)
  have frame : FirmwareByteFrame Protected before (iretData exited) := by
    intro point member
    exact memoryFrame point (within point member)
  exact ⟨⟨image,25,exited,{world with keys:=remaining},key,valid,body,service,abi,frame⟩⟩

/-- Supply the main theorem's exact guarded keyboard availability interface
from initial physical/RAM compatibility. Global CPU/service transport of this
compatibility and complete main correctness remain separate open duties. -/
theorem original_keyboard_availability {Protected : Address → Prop}
    (within : ∀ point,Protected point → SafePoint point) :
    AdmittedKeyboardAvailability LoadedKeyboardCompatible Protected := by
  constructor
  intro before world code entry layout cs ds forward function nonempty compatible
  cases keys : world.keys with
  | nil => exact False.elim (nonempty keys)
  | cons key remaining =>
    exact original_witness_exists within layout compatible.vector compatible.loaded cs ds entry forward
      world key remaining keys function (compatible.first key remaining keys)

end SectorLisp.X86.FirmwareKeyboardOriginalAvailability
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_witness_exists
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_keyboard_availability
