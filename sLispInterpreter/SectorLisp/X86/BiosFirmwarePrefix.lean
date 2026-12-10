import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.BiosFirmwareWitness

namespace SectorLisp.X86

/-- Actual INT98/firmware/IRET is a first-stop-guarded prefix with its exact
count and processed key. No physical BIOS body or output is substituted. -/
theorem keyboard_firmware_prefix {before : State} {world : BiosWorld}
    (witness : KeyboardFirmwareWitness before world) (code : RuntimeCodeLoaded before) (entry : before.ip=98) :
    BiosExecutionPrefix (fun state => state.ip=118) (witness.firmwareCount+2) before
      (iretData witness.exited) world witness.after [.keyboard witness.key] := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have call : BiosMachineCall (witness.firmwareCount+2) before (iretData witness.exited) world witness.after (.keyboard witness.key) :=
    .run decoded witness.valid witness.firmware witness.returned witness.service rfl
  apply bios_prefix_service_one ?_ call
  change before.ip≠118
  rw [entry]
  decide

/-- Actual INT151 retains the true request and finite firmware count while
remaining before the interpreter stop. Firmware-internal IPs are not stops. -/
theorem teletype_firmware_prefix {before : State} {world : BiosWorld}
    (witness : TeletypeFirmwareWitness before world) (code : RuntimeCodeLoaded before) (entry : before.ip=151) :
    BiosExecutionPrefix (fun state => state.ip=118) (witness.firmwareCount+2) before
      (iretData witness.exited) world witness.after [.teletype witness.request] := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  have call : BiosMachineCall (witness.firmwareCount+2) before (iretData witness.exited) world witness.after (.teletype witness.request) :=
    .run decoded witness.valid witness.firmware witness.returned witness.service rfl
  apply bios_prefix_service_one ?_ call
  change before.ip≠118
  rw [entry]
  decide

end SectorLisp.X86

#print axioms SectorLisp.X86.keyboard_firmware_prefix
#print axioms SectorLisp.X86.teletype_firmware_prefix
