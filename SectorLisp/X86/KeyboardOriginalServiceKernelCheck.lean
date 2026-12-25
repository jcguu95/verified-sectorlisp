import SectorLisp.X86.KeyboardOriginalAbiKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardOriginalService
open FirmwareKeyboardProgramDraft FirmwareKeyboardOriginalAbi
open ContextualFirmwareDesignDraft

/-- Independent initial queue/RAM compatibility at the current cursor.
It mentions no desired future CPU state or firmware execution. -/
def FirstKeyInRam (before : State) (key : BiosKey) : Prop :=
  read16 before.memory (physical inputSegment (read16 before.memory (physical keyboardSegment 256)))=key.word

/-- An actual original handler service is derived from initial RAM, an
available queue head and the original independent ABI. Global environment
transport, following queue entries and complete main correctness remain open. -/
theorem original_service_exists {before : State} (layout : InterruptLayout before)
    (vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory)
    (loaded : FirmwareKeyboardFetchDraft.HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0) (entry : before.ip=98)
    (forward : before.flags.direction=false) (image : Word) (valid : FlagsImage before.flags image)
    (world : BiosWorld) (key : BiosKey) (remaining : List BiosKey)
    (available : world.keys=key::remaining) (function : readByteReg before .ah=0)
    (memory : FirstKeyInRam before key) :
    ∃ exited, FirstIretFirmwareBody 25 (interruptData before (BitVec.ofNat 8 22) 2 image) exited ∧
      KeyboardFirmwareFrame before exited image ∧
      BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world
        {world with keys:=remaining} (.keyboard key) := by
  obtain ⟨exited,body,abi,privateKey,keySource⟩:=
    original_abi_exists layout vector loaded cs ds entry forward image valid
  have enteredFunction : readByteReg (interruptData before (BitVec.ofNat 8 22) 2 image) .ah=0 := by
    exact function
  have result : exited.regs .ax=key.word := keySource.trans memory
  exact ⟨exited,body,abi,.keyboard world key remaining available enteredFunction result⟩

end SectorLisp.X86.FirmwareKeyboardOriginalService
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalService.original_service_exists
