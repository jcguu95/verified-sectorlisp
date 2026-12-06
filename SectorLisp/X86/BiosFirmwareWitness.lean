import SectorLisp.X86.GetTokenKeyboardCall
import SectorLisp.X86.PutCharBiosCall

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Finite keyboard environment evidence contains only a real firmware path,
service observation and independent ABI. No token, Lisp result, interpreter
return address or successful interpreter state is supplied. -/
structure KeyboardFirmwareWitness (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  key : BiosKey
  valid : FlagsImage before.flags image
  firmware : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited
  returned : ArchitectureCore.decode (fetch exited)=some (.iret,1)
  service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world after (.keyboard key)
  abi : KeyboardFirmwareFrame before exited image

/-- Teletype evidence likewise supplies actual firmware termination and ABI,
not a rendered glyph or an interpreter output. The request is checked against
actual entered AL/BH/BL by BiosService. -/
structure TeletypeFirmwareWitness (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  request : TeletypeRequest
  valid : FlagsImage before.flags image
  firmware : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited
  returned : ArchitectureCore.decode (fetch exited)=some (.iret,1)
  service : BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world after (.teletype request)
  abi : PutCharFirmwareFrame before exited image

/-- Fixed interpreter bytes establish the actual INT98; the finite external
witness establishes its body/IRET/service. Both are necessary. -/
theorem keyboard_firmware_witness_execution {before : State} {world : BiosWorld}
    (witness : KeyboardFirmwareWitness before world) (layout : InterruptLayout before)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98) :
    ArchitectureCore.Steps (witness.firmwareCount+2) before (iretData witness.exited) ∧
      BiosExecution (witness.firmwareCount+2) before (iretData witness.exited) world witness.after [.keyboard witness.key] ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after := by
  have consumed := fetch_runtime_prefix code 98 2 entry (by decide) (by decide)
  have certificate : ∀ suffix : List Nat,
      ArchitectureCore.decode ((List.range 2).map (fun i => binaryByte (98+i))++suffix)=
        some (.interrupt (BitVec.ofNat 8 22),2) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := certificate ((fetch before).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact (get_token_keyboard_call_execution layout entry witness.valid decoded witness.firmware
    witness.returned witness.service witness.abi).2

/-- INT151 decoding stays tied to the actual fixed image, while its firmware
path is independent environment evidence. No firmware instruction is skipped
in the architecture count. -/
theorem teletype_firmware_witness_execution {before : State} {world : BiosWorld}
    (witness : TeletypeFirmwareWitness before world) (layout : InterruptLayout before)
    (code : RuntimeCodeLoaded before) (entry : before.ip=151) :
    ArchitectureCore.Steps (witness.firmwareCount+2) before (iretData witness.exited) ∧
      BiosExecution (witness.firmwareCount+2) before (iretData witness.exited) world witness.after [.teletype witness.request] ∧
      PutCharBiosPost before (iretData witness.exited) witness.request world witness.after := by
  have consumed := fetch_runtime_prefix code 151 2 entry (by decide) (by decide)
  have certificate : ∀ suffix : List Nat,
      ArchitectureCore.decode ((List.range 2).map (fun i => binaryByte (151+i))++suffix)=
        some (.interrupt (BitVec.ofNat 8 16),2) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := certificate ((fetch before).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact (put_char_bios_call_execution layout entry witness.valid decoded witness.firmware
    witness.returned witness.service witness.abi).2

end SectorLisp.X86

#print axioms SectorLisp.X86.keyboard_firmware_witness_execution
#print axioms SectorLisp.X86.teletype_firmware_witness_execution
