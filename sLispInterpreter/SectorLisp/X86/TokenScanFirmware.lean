import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86

/-- Environment evidence for one actual loop iteration. It selects an
allowed XOR AF and finite firmware paths at the true computed INT states.
There is no interpreter output, token result or successful loop in this data. -/
structure TokenIterationFirmware (before : State) (world : BiosWorld) where
  auxiliary : Bool
  keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world
  echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after

/-- An explicit termination/ABI condition on the chosen BIOS environment:
at every resource-valid loop entry with pending input, it can supply finite
keyboard and echo firmware executions. The RAM invariant is only an input;
no Lisp or token result is supplied. This is a conditional environment
contract, not a proof that arbitrary physical firmware meets it. -/
structure TokenScanFirmwareSupply (scratch : Nat) (records : List (Nat × List Byte)) (finish : Nat) where
  next : ∀ {semantic : AssemblyLisp.EvalState} {st : State} {world : BiosWorld} {token : List Byte},
    TokenLoopReady semantic st scratch token records finish world.keys.length →
    st.ip=88 → world.keys≠[] → TokenIterationFirmware st world

private theorem token_firmware_keyboard_queue {entered exited : State} {before after : BiosWorld} {key : BiosKey}
    (service : BiosService entered exited before after (.keyboard key)) : before.keys=key::after.keys := by
  cases service with
  | keyboard world remaining available function result => exact available

/-- The environment evidence consumes exactly the next processed key;
all echo requests preserve the remaining keyboard queue. -/
theorem token_iteration_firmware_queue {before : State} {world : BiosWorld}
    (firmware : TokenIterationFirmware before world) : world.keys=firmware.keyboard.key::firmware.echo.after.keys := by
  rw [get_token_echo_witness_queue firmware.echo]
  exact token_firmware_keyboard_queue firmware.keyboard.service

end SectorLisp.X86

#print axioms SectorLisp.X86.token_iteration_firmware_queue
