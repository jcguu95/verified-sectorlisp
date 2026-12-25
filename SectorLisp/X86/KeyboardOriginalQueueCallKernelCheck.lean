import SectorLisp.X86.KeyboardOriginalCursorAbiKernelCheck
import SectorLisp.X86.KeyboardQueueRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardOriginalQueueCall
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardOriginalCursorAbi
open FirmwareKeyboardQueueRam FirmwareKeyboardOriginalService FirmwareKeyboardOriginalAvailability
open FirmwareAdmittedServiceWitnessDraft ContextualFirmwareDesignDraft FirmwareBoundaryDraft

/-- Construct the actual original27-step admitted keyboard call and retain
initial physical compatibility for the whole remaining queue. Global transport
of arbitrary admitted BIOS calls is a separate obligation. -/
theorem original_queue_call_exists {before : State} (code : RuntimeCodeLoaded before)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (ds : before.segments .ds=0x7c0) (entry : before.ip=98)
    (forward : before.flags.direction=false) (world : BiosWorld)
    (key : BiosKey) (tail : List BiosKey) (keys : world.keys=key::tail)
    (function : readByteReg before .ah=0) (compatible : LoadedQueueCompatible before world) :
    ∃ out, AdmittedBiosCall FirmwareKeyboardProtectedMemory.SafePoint 27 before out
      world {world with keys:=tail} (.keyboard key) ∧
      GetTokenKeyboardPost before out key world {world with keys:=tail} ∧
      LoadedQueueCompatible out {world with keys:=tail} := by
  let image:=encodeFlags before.flags
  have valid : FlagsImage before.flags image:=flags_encode_decode before.flags
  obtain ⟨exited,body,abi,privateKey,keyOrigin,frame,cursor⟩:=original_cursor_abi_exists
    layout compatible.vector compatible.loaded cs ds entry forward image valid
  have first:=(queue_implies_head compatible).first key tail keys
  have service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image)
      exited world {world with keys:=tail} (.keyboard key) :=
    .keyboard world key tail keys function (keyOrigin.trans first)
  have returnedFrame : FirmwareByteFrame FirmwareKeyboardProtectedMemory.SafePoint before (iretData exited) := frame
  let witness : AdmittedKeyboardFirmwareWitness FirmwareKeyboardProtectedMemory.SafePoint before world :=
    ⟨image,25,exited,{world with keys:=tail},key,valid,body,service,abi,returnedFrame⟩
  have actual:=admitted_keyboard_firmware_witness_call witness layout code entry
  have remaining:=queue_after_keyboard compatible keys returnedFrame cursor
  exact ⟨iretData exited,actual.1,actual.2,remaining⟩

end SectorLisp.X86.FirmwareKeyboardOriginalQueueCall
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalQueueCall.original_queue_call_exists
