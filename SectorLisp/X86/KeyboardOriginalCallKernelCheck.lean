import SectorLisp.X86.KeyboardOriginalServiceKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardOriginalCall
open FirmwareKeyboardOriginalService FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareBoundaryDraft ContextualFirmwareDesignDraft

/-- The original fixed binary's INT98, constructed25-step handler and IRET
produce the complete27-step keyboard-call postcondition. Initial queue/RAM
compatibility is explicit; global main transport remains a separate duty. -/
theorem original_call_exists {before : State} (code : RuntimeCodeLoaded before)
    (layout : InterruptLayout before)
    (vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory)
    (loaded : HandlerCodeLoaded before.memory) (cs : before.segments .cs=0x7c0)
    (ds : before.segments .ds=0x7c0) (entry : before.ip=98) (forward : before.flags.direction=false)
    (image : Word) (valid : FlagsImage before.flags image) (world : BiosWorld) (key : BiosKey)
    (remaining : List BiosKey) (available : world.keys=key::remaining)
    (function : readByteReg before .ah=0) (memory : FirstKeyInRam before key) :
    ∃ out, BiosMachineCall 27 before out world {world with keys:=remaining} (.keyboard key) ∧
      ArchitectureCore.Steps 27 before out ∧
      BiosExecution 27 before out world {world with keys:=remaining} [.keyboard key] ∧
      GetTokenKeyboardPost before out key world {world with keys:=remaining} := by
  obtain ⟨exited,body,abi,service⟩:=original_service_exists layout vector loaded cs ds entry
    forward image valid world key remaining available function memory
  have decoded:=ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have actual:=get_token_keyboard_call_execution layout entry valid decoded
    (first_iret_body_steps body) (first_iret_body_returned body) service abi
  exact ⟨iretData exited,actual⟩

end SectorLisp.X86.FirmwareKeyboardOriginalCall
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalCall.original_call_exists
