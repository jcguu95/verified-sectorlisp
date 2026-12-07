import SectorLisp.AssemblyRead
import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Service evidence checks the request against actual INT-entered registers.
INT changes stack/control state, so its submitted AL/BH/BL equal before's. -/
theorem teletype_firmware_witness_request {before : State} {world : BiosWorld}
    (witness : TeletypeFirmwareWitness before world) :
    witness.request = teletypeRequest before := by
  exact (bios_teletype_observation witness.service).1.trans rfl

/-- MOV BP,AX; CALL; MOV AH,0Eh preserve the actual submitted AL and BX.
The first request is obtained from BiosService, not an expected output byte. -/
theorem get_token_echo_firmware_request {before : State} {world : BiosWorld}
    (video : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall before)) world) :
    video.request = teletypeRequest before := by
  have registers := get_token_echo_registers before
  have ax : (getTokenEchoCall before).regs .ax = before.regs .ax :=
    registers.2.2.1 .ax (by decide) (by decide)
  have bx : (getTokenEchoCall before).regs .bx = before.regs .bx :=
    registers.2.2.1 .bx (by decide) (by decide)
  rw [teletype_firmware_witness_request video,
    (put_char_request_frame (getTokenEchoCall before)).2.1]
  simp only [teletypeRequest,readByteReg,byteRegWord,byteRegHigh,ax,bx]

/-- Both finite actual echo witnesses have the computed request sequence.
CR's second LF request follows the real first firmware exit and CMP/JE/XOR;
its page/color preservation uses the independent firmware ABI. This is an
actual witness-to-event theorem, with no desired request sequence premise. -/
theorem get_token_echo_witness_events {before : State} {world : BiosWorld}
    {heap : Heap} {next : Nat} {key : BiosKey}
    (witness : GetTokenEchoFirmwareWitness before world)
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip = 100) (cs : before.segments .cs = 0x7c0)
    (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768)
    (character : readByteReg before .al = key.ascii) :
    witness.events =
      (AssemblyReader.keyRequests
        ⟨readByteReg before .bh,readByteReg before .bl⟩ key).map BiosEvent.teletype := by
  cases witness with
  | single notCr video =>
    have keyNotCr : key.ascii ≠ BitVec.ofNat 8 13 := by
      rw [← character]
      exact notCr
    change [BiosEvent.teletype video.request] = _
    rw [get_token_echo_firmware_request video]
    simp [AssemblyReader.keyRequests,keyNotCr,teletypeRequest,character]
  | cr isCr first auxiliary second =>
    have echo := get_token_echo_prelude_execution rep code entry cs ss (by omega) upper world
    have registers := get_token_echo_registers before
    have decrement : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
      word_decrement_toNat _ 2 (by omega)
    have layout : InterruptLayout (putCharRequestState (getTokenEchoCall before)) := by
      refine ⟨(congrFun registers.2.2.2.1 .ss).trans ss,?_,?_⟩
      · change 512+6 ≤ ((getTokenEchoCall before).regs .sp).toNat
        rw [registers.1,decrement]
        omega
      · change ((getTokenEchoCall before).regs .sp).toNat+1 < 32768
        rw [registers.1,decrement]
        omega
    have echoCr : readByteReg (getTokenEchoCall before) .al = BitVec.ofNat 8 13 := by
      have ax := registers.2.2.1 .ax (by decide) (by decide)
      simpa [readByteReg,byteRegWord,byteRegHigh,ax] using isCr
    have prefixRun := put_char_cr_prefix_execution echo.2.2.2.1 echo.2.2.2.2.1
      ((congrFun registers.2.2.2.1 .cs).trans cs) layout echoCr
      first.valid first.firmware first.returned first.service first.abi auxiliary
    have prefixPost := prefixRun.2.2
    have bx : (putCharLfStart auxiliary first.exited).regs .bx = before.regs .bx :=
      (prefixPost.registers .bx (by decide)).trans
        (registers.2.2.1 .bx (by decide) (by decide))
    have page : readByteReg (putCharLfStart auxiliary first.exited) .bh =
        readByteReg before .bh := by
      simp only [readByteReg,byteRegWord,byteRegHigh,bx]
    have color : readByteReg (putCharLfStart auxiliary first.exited) .bl =
        readByteReg before .bl := by
      simp only [readByteReg,byteRegWord,byteRegHigh,bx]
    have secondRequest : second.request =
        ⟨BitVec.ofNat 8 10,readByteReg before .bh,readByteReg before .bl⟩ := by
      rw [teletype_firmware_witness_request second,
        (put_char_request_frame (putCharLfStart auxiliary first.exited)).2.1]
      simp only [teletypeRequest,prefixPost.character,page,color]
    have keyCr : key.ascii = BitVec.ofNat 8 13 := character.symm.trans isCr
    change [BiosEvent.teletype first.request,BiosEvent.teletype second.request] = _
    rw [get_token_echo_firmware_request first,secondRequest]
    simp [AssemblyReader.keyRequests,keyCr,teletypeRequest,isCr]

end SectorLisp.X86

#print axioms SectorLisp.X86.teletype_firmware_witness_request
#print axioms SectorLisp.X86.get_token_echo_firmware_request
#print axioms SectorLisp.X86.get_token_echo_witness_events
