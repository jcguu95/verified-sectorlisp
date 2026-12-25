import SectorLisp.X86.PrintObservedFirmwareEnvironment
import SectorLisp.X86.RuntimeCode
import SectorLisp.X86.PrintFirmwareEnvironment
import SectorLisp.X86.InterruptFrame

namespace SectorLisp.X86.FirmwareCounterstate

/-- Concrete memory satisfying the global PRINT supply preconditions while its BIOS target cannot decode. -/
def badMemory (address : Address) : Byte :=
  if 31744 ≤ address.toNat ∧ address.toNat < 31744+471 then
    BitVec.ofNat 8 (binaryByte (address.toNat-31744))
  else if address.toNat=67 then BitVec.ofNat 8 16
  else if address.toNat=64 ∨ address.toNat=65 ∨ address.toNat=66 then BitVec.ofNat 8 0
  else BitVec.ofNat 8 15

def badFlags : Flags :=
  ⟨false,false,false,false,false,false,false,false,false⟩

def badState : State where
  regs := fun reg => if reg=.sp then 600 else 0
  segments := fun _ => 0x7c0
  ip := 149
  flags := badFlags
  memory := badMemory

private theorem list_byte_getD_bound (bytes : List Nat) :
    (∀ byte ∈ bytes, byte < 256) →
    ∀ offset : Nat, (bytes[offset]?).getD 0 < 256 := by
  induction bytes with
  | nil => intro bounded offset; simp
  | cons head tail ih =>
    intro bounded offset
    cases offset with
    | zero => simpa using bounded head (by simp)
    | succ offset =>
      have tailBound : ∀ byte ∈ tail, byte < 256 := by
        intro byte member
        exact bounded byte (by simp [member])
      simpa using ih tailBound offset

theorem binaryByte_lt256 (offset : Nat) : binaryByte offset < 256 := by
  unfold binaryByte
  exact list_byte_getD_bound Binary.bytes Binary.byte_range offset

theorem bad_runtime_code : RuntimeCodeLoaded badState := by
  intro offset bounded
  change (badMemory (physical 0x7c0 (BitVec.ofNat 16 offset))).toNat=binaryByte offset
  have offsetBound : offset < 65536 := by omega
  have offsetNat : (BitVec.ofNat 16 offset).toNat=offset := by
    change offset % 65536=offset
    exact Nat.mod_eq_of_lt offsetBound
  have addressNat : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat,offsetNat]
  have codeRange : 31744 ≤ (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat ∧
      (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat < 31744+471 := by
    rw [addressNat]
    omega
  have index : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat-31744=offset := by
    rw [addressNat]
    omega
  unfold badMemory
  rw [ite_eq_left codeRange,index]
  change binaryByte offset % 256=binaryByte offset
  exact Nat.mod_eq_of_lt (binaryByte_lt256 offset)

theorem bad_ip : badState.ip=149 := by decide

theorem bad_cs : badState.segments .cs=0x7c0 := by decide

theorem bad_ss : badState.segments .ss=0x7c0 := by decide

theorem bad_sp : (badState.regs .sp).toNat=600 := by decide

theorem bad_print_entry :
    RuntimeCodeLoaded badState ∧ badState.ip=149 ∧
      badState.segments .cs=0x7c0 ∧ badState.segments .ss=0x7c0 ∧
      518≤(badState.regs .sp).toNat ∧ (badState.regs .sp).toNat+1<32768 := by
  refine ⟨bad_runtime_code,?_,?_,?_,?_,?_⟩ <;> decide

theorem bad_interrupt_layout : InterruptLayout badState := by
  exact ⟨bad_ss,by decide,by decide⟩

theorem bad_vector_bytes :
    badMemory (BitVec.ofNat 20 64)=BitVec.ofNat 8 0 ∧
      badMemory (BitVec.ofNat 20 65)=BitVec.ofNat 8 0 ∧
      badMemory (BitVec.ofNat 20 66)=BitVec.ofNat 8 0 ∧
      badMemory (BitVec.ofNat 20 67)=BitVec.ofNat 8 16 := by decide

end SectorLisp.X86.FirmwareCounterstate

namespace SectorLisp.X86.FirmwareCounterstate

/-- Exact handler and decoder facts used to refute the global supply assumption. -/
theorem unsupported_fifteen_six :
    ArchitectureCore.decode [15,15,15,15,15,15]=none := by decide

private theorem request_memory : (putCharRequestState badState).memory=badMemory := by
  exact (put_char_request_frame badState).2.2.1

private theorem request_segments : (putCharRequestState badState).segments=
    (fun _ => BitVec.ofNat 16 1984) := by
  funext segment
  exact (congrFun (put_char_request_frame badState).2.2.2.1 segment).trans (by rfl)

private theorem request_sp : (putCharRequestState badState).regs .sp=BitVec.ofNat 16 600 := by
  exact ((put_char_request_frame badState).2.2.2.2.2 .sp (by decide)).trans (by decide)

/-- INT writes only boot-stack32338..32343; actual IVT64..67 remains.
The interrupt stack writes preserve the IVT bytes. -/
theorem bad_interrupt_target (image : Word) :
    (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).segments .cs=
        BitVec.ofNat 16 4096 ∧
      (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).ip=
        BitVec.ofNat 16 0 := by
  have layout : InterruptLayout (putCharRequestState badState) := by
    refine ⟨?_,?_,?_⟩
    · exact (congrFun request_segments .ss).trans (by decide)
    · rw [request_sp]
      decide
    · rw [request_sp]
      decide
  have low (point : Address) (bound : point.toNat≤67) :
      (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory point=
        badMemory point := by
    have outside : point.toNat<32338 := by omega
    have same := interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image
      (Or.inl (by rw [request_sp]; change point.toNat<32338; exact outside))
    exact same.trans (congrFun request_memory point)
  let csMemory : Memory := write16
    (write16 (putCharRequestState badState).memory
      (physical ((putCharRequestState badState).segments .ss)
        ((putCharRequestState badState).regs .sp-BitVec.ofNat 16 2)) image)
    (physical ((putCharRequestState badState).segments .ss)
      ((putCharRequestState badState).regs .sp-BitVec.ofNat 16 4))
    ((putCharRequestState badState).segments .cs)
  have savedAddress : physical ((putCharRequestState badState).segments .ss)
      ((putCharRequestState badState).regs .sp-BitVec.ofNat 16 6)=BitVec.ofNat 20 32338 := by
    rw [request_segments,request_sp]
    decide
  have thirdFrame (point : Address) (bound : point.toNat≤67) :
      write16 csMemory
        (physical ((putCharRequestState badState).segments .ss)
          ((putCharRequestState badState).regs .sp-BitVec.ofNat 16 6))
        ((putCharRequestState badState).ip+BitVec.ofNat 16 2) point=csMemory point := by
    rw [savedAddress]
    apply write16_interval_frame (lower := 32338) (upper := 32344)
    · decide
    · decide
    · decide
    · exact Or.inl (by omega)
  have cs66 : csMemory (BitVec.ofNat 20 66)=badMemory (BitVec.ofNat 20 66) := by
    rw [← thirdFrame (BitVec.ofNat 20 66) (by decide)]
    change (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory
      (BitVec.ofNat 20 66)=badMemory (BitVec.ofNat 20 66)
    exact low _ (by decide)
  have cs67 : csMemory (BitVec.ofNat 20 67)=badMemory (BitVec.ofNat 20 67) := by
    rw [← thirdFrame (BitVec.ofNat 20 67) (by decide)]
    change (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory
      (BitVec.ofNat 20 67)=badMemory (BitVec.ofNat 20 67)
    exact low _ (by decide)
  change read16 csMemory (BitVec.ofNat 20 66)=BitVec.ofNat 16 4096 ∧
    read16 (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory
      (BitVec.ofNat 20 64)=BitVec.ofNat 16 0
  constructor
  · unfold read16
    rw [show (BitVec.ofNat 20 66 : Address)+1=BitVec.ofNat 20 67 from by decide,cs66,cs67]
    decide
  · unfold read16
    rw [show (BitVec.ofNat 20 64 : Address)+1=BitVec.ofNat 20 65 from by decide,
      low (BitVec.ofNat 20 64) (by decide),low (BitVec.ofNat 20 65) (by decide)]
    decide

/-- Actual target65536..65541 is outside code/IVT/stack ranges for every
saved FLAGS image. The fetch is independent of the saved FLAGS image. -/
theorem bad_interrupt_fetch (image : Word) :
    fetch (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image)=
      [15,15,15,15,15,15] := by
  have layout : InterruptLayout (putCharRequestState badState) := by
    refine ⟨?_,?_,?_⟩
    · exact (congrFun request_segments .ss).trans (by decide)
    · rw [request_sp]
      decide
    · rw [request_sp]
      decide
  have far (point : Address) (high : 65536≤point.toNat) :
      (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory point=
        badMemory point := by
    have outside : 31744+((putCharRequestState badState).regs .sp).toNat≤point.toNat := by
      rw [request_sp]
      change 32344≤point.toNat
      omega
    exact (interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image (Or.inr outside)).trans
      (congrFun request_memory point)
  have target := bad_interrupt_target image
  simp only [fetch,target.1,target.2]
  change [
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65536)).toNat,
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65537)).toNat,
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65538)).toNat,
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65539)).toNat,
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65540)).toNat,
    ((interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 image).memory (BitVec.ofNat 20 65541)).toNat]=
      [15,15,15,15,15,15]
  rw [far (BitVec.ofNat 20 65536) (by decide),far (BitVec.ofNat 20 65537) (by decide),
    far (BitVec.ofNat 20 65538) (by decide),far (BitVec.ofNat 20 65539) (by decide),
    far (BitVec.ofNat 20 65540) (by decide),far (BitVec.ofNat 20 65541) (by decide)]
  decide

theorem decode_available_of_finite_iret_b
    {count : Nat} {entered exited : State}
    (body : ArchitectureCore.Steps count entered exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1)) :
    ∃ instruction length, ArchitectureCore.decode (fetch entered)=some (instruction,length) := by
  cases body with
  | zero => exact ⟨.iret,1,returned⟩
  | succ step _ =>
    obtain ⟨instruction,length,decoded,action⟩ := step
    exact ⟨instruction,length,decoded⟩

/-- No finite actual handler path can reach the required decoded IRET. -/
theorem bad_teletype_no_witness (world : BiosWorld) :
    ¬ Nonempty (TeletypeFirmwareWitness (putCharRequestState badState) world) := by
  rintro ⟨witness⟩
  obtain ⟨instruction,length,decoded⟩ :=
    decode_available_of_finite_iret_b witness.firmware witness.returned
  have missing : ArchitectureCore.decode
      (fetch (interruptData (putCharRequestState badState) (BitVec.ofNat 8 16) 2 witness.image))=none := by
    rw [bad_interrupt_fetch witness.image]
    exact unsupported_fifteen_six
  rw [missing] at decoded
  cases decoded

end SectorLisp.X86.FirmwareCounterstate

namespace SectorLisp.X86.FirmwareCounterstate

/-- The unrestricted global PRINT supply condition is impossible. This diagnoses
the old interpreter contract; it does not repair its firmware boundary. -/
theorem print_environment_unavailable : ¬ PrintFirmwareEnvironment := by
  intro environment
  let world : BiosWorld := ⟨[],[]⟩
  obtain ⟨code,ip,cs,ss,lower,upper⟩ := bad_print_entry
  exact bad_teletype_no_witness world
    (environment.teletype badState world code ip cs ss lower upper)

end SectorLisp.X86.FirmwareCounterstate

#print axioms SectorLisp.X86.FirmwareCounterstate.binaryByte_lt256
#print axioms SectorLisp.X86.FirmwareCounterstate.bad_runtime_code
#print axioms SectorLisp.X86.FirmwareCounterstate.bad_print_entry
#print axioms SectorLisp.X86.FirmwareCounterstate.unsupported_fifteen_six
#print axioms SectorLisp.X86.FirmwareCounterstate.bad_interrupt_target
#print axioms SectorLisp.X86.FirmwareCounterstate.bad_interrupt_fetch
#print axioms SectorLisp.X86.FirmwareCounterstate.decode_available_of_finite_iret_b
#print axioms SectorLisp.X86.FirmwareCounterstate.bad_teletype_no_witness
#print axioms SectorLisp.X86.FirmwareCounterstate.print_environment_unavailable

namespace SectorLisp.X86.FirmwareCounterstate

/-- The public interpreter entry requires this stronger environment, which
contains the impossible global PRINT supply condition. -/
theorem print_observed_environment_unavailable : ¬ PrintObservedFirmwareEnvironment := by
  intro environment
  exact print_environment_unavailable environment.supply

end SectorLisp.X86.FirmwareCounterstate

#print axioms SectorLisp.X86.FirmwareCounterstate.print_observed_environment_unavailable
