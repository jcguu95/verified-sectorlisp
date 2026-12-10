import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Boot-segment bytes below the complete GetToken CALL+INT save interval.
These include unused future name-table bytes, not just represented names. -/
def TokenLowerProtected (before : State) (point : Address) : Prop :=
  31744≤point.toNat ∧ point.toNat<97280 ∧
    point.toNat<31744+((before.regs .sp).toNat-8)

theorem get_token_keyboard_lower_frame {before out : State} {key : BiosKey}
    {world after : BiosWorld} (post : GetTokenKeyboardPost before out key world after)
    {point : Address} (protection : TokenLowerProtected before point) :
    out.memory point=before.memory point := by
  exact post.bytes point ⟨protection.1,protection.2.1,Or.inl (by have below := protection.2.2; omega)⟩

/-- The same supplied echo firmware witness preserves every boot byte
below the actual eight-byte save interval, for both ordinary and CR/LF
output. No zero-byte premise or name-table membership is required. -/
theorem get_token_echo_lower_frame {before : State} {world : BiosWorld} {heap : Heap} {next : Nat}
    (witness : GetTokenEchoFirmwareWitness before world)
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    {point : Address} (protection : TokenLowerProtected before point) :
    witness.out.memory point=before.memory point := by
  have call := get_token_echo_prelude_execution rep code entry cs ss (by omega) upper world
  have regs := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : InterruptLayout (putCharRequestState (getTokenEchoCall before)) := by
    refine ⟨(congrFun regs.2.2.2.1 .ss).trans ss,?_,?_⟩
    · change 518≤((getTokenEchoCall before).regs .sp).toNat
      rw [regs.1,decrement]
      omega
    · change ((getTokenEchoCall before).regs .sp).toNat+1<32768
      rw [regs.1,decrement]
      omega
  have calledCs : (getTokenEchoCall before).segments .cs=0x7c0 := (congrFun regs.2.2.2.1 .cs).trans cs
  have calledAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [regs.2.2.1 .ax (by decide) (by decide)]
  have protectedCall : PutCharBootProtected (getTokenEchoCall before) point := by
    refine ⟨protection.1,protection.2.1,Or.inl ?_⟩
    rw [regs.1,decrement]
    have below := protection.2.2
    omega
  have callByte : (getTokenEchoCall before).memory point=before.memory point :=
    get_token_echo_byte_frame entry ss (by omega) upper
      (Or.inl (by have below := protection.2.2; omega))
  cases witness with
  | single notCr video =>
    have proc := put_char_single_execution call.2.2.2.1 call.2.2.2.2.1 calledCs layout
      (by rw [calledAl]; exact notCr) video.valid video.firmware video.returned video.service video.abi
    exact (proc.2.2.bytes point protectedCall).trans callByte
  | cr isCr first auxiliary second =>
    have proc := put_char_cr_execution call.2.2.2.1 call.2.2.2.2.1 calledCs layout
      (by rw [calledAl]; exact isCr) first.valid first.firmware first.returned first.service first.abi auxiliary
      second.valid second.firmware second.returned second.service second.abi
    exact (proc.2.2.bytes point protectedCall).trans callByte

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_keyboard_lower_frame
#print axioms SectorLisp.X86.get_token_echo_lower_frame
