import SectorLisp.X86.KeyboardInputSavedRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardBootFrame
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardInputSegment
open FirmwareKeyboardInputReadPipeline FirmwareKeyboardInputSavedRam

/-- Preserve boot-segment bytes outside the handler's one temporary word. -/
def BootFrame (slot : Word) (before out : Memory) : Prop :=
  ∀ point : Address, point.toNat<196608 → point≠physical 0x7c0 slot →
    point≠physical 0x7c0 slot+1 → out point=before point

theorem BootFrame.refl (slot : Word) (memory : Memory) : BootFrame slot memory memory :=
  fun _ _ _ _=>rfl

theorem BootFrame.trans {slot : Word} {before middle out : Memory}
    (first : BootFrame slot before middle) (second : BootFrame slot middle out) :
    BootFrame slot before out := fun offset lower a b=>(second offset lower a b).trans (first offset lower a b)

theorem boot_store (slot value : Word) (memory : Memory) :
    BootFrame slot memory (write16 memory (physical 0x7c0 slot) value) := by
  intro offset lower a b;exact write16_frame a b

theorem private_store (slot offset value : Word) (memory : Memory) :
    BootFrame slot memory (write16 memory (physical keyboardSegment offset) value) := by
  intro point upper a b
  have lower : 196608≤(physical keyboardSegment offset).toNat := by
    have bound:=offset.isLt
    change 196608≤(196608+offset.toNat)%1048576
    rw [Nat.mod_eq_of_lt (by omega : 196608+offset.toNat<1048576)];omega
  have next : (physical keyboardSegment offset+1).toNat=(physical keyboardSegment offset).toNat+1 := by
    have bound:=offset.isLt
    change ((196608+offset.toNat)%1048576+1)%1048576=(196608+offset.toNat)%1048576+1
    rw [Nat.mod_eq_of_lt (by omega : 196608+offset.toNat<1048576)]
    exact Nat.mod_eq_of_lt (by omega)
  apply write16_frame
  · intro equal;have same:=congrArg BitVec.toNat equal;omega
  · intro equal;have same:=congrArg BitVec.toNat equal;rw [next] at same;omega

/-- The saved CS/FLAGS words beyond the temporary IP slot are untouched. -/
theorem saved_word {slot : Word} {before out : Memory} (frame : BootFrame slot before out)
    (distance : Nat) (positive : 2≤distance) (small : distance≤4)
    (bound : slot.toNat+5<65536) :
    read16 out (physical 0x7c0 (slot+BitVec.ofNat 16 distance))=
      read16 before (physical 0x7c0 (slot+BitVec.ofNat 16 distance)) := by
  have d : distance<65536 := by omega
  have offset : (slot+BitVec.ofNat 16 distance).toNat=slot.toNat+distance := by
    change (slot.toNat+distance%65536)%65536=slot.toNat+distance
    rw [Nat.mod_eq_of_lt d];exact Nat.mod_eq_of_lt (by omega)
  have location : (physical 0x7c0 (slot+BitVec.ofNat 16 distance)).toNat=31744+slot.toNat+distance := by
    rw [physical_boot_toNat,offset];omega
  have locationNext : (physical 0x7c0 (slot+BitVec.ofNat 16 distance)+1).toNat=31744+slot.toNat+distance+1 := by
    change ((physical 0x7c0 (slot+BitVec.ofNat 16 distance)).toNat+1)%1048576=_
    rw [location];exact Nat.mod_eq_of_lt (by omega)
  have target : (physical 0x7c0 slot).toNat=31744+slot.toNat := physical_boot_toNat slot
  have targetNext : (physical 0x7c0 slot+1).toNat=31744+slot.toNat+1 := by
    change ((physical 0x7c0 slot).toNat+1)%1048576=_
    rw [target];exact Nat.mod_eq_of_lt (by omega)
  have a : physical 0x7c0 (slot+BitVec.ofNat 16 distance)≠physical 0x7c0 slot := by
    intro equal;have same:=congrArg BitVec.toNat equal;rw [location,target] at same;omega
  have b : physical 0x7c0 (slot+BitVec.ofNat 16 distance)≠physical 0x7c0 slot+1 := by
    intro equal;have same:=congrArg BitVec.toNat equal;rw [location,targetNext] at same;omega
  have c : physical 0x7c0 (slot+BitVec.ofNat 16 distance)+1≠physical 0x7c0 slot := by
    intro equal;have same:=congrArg BitVec.toNat equal;rw [locationNext,target] at same;omega
  have e : physical 0x7c0 (slot+BitVec.ofNat 16 distance)+1≠physical 0x7c0 slot+1 := by
    intro equal;have same:=congrArg BitVec.toNat equal;rw [locationNext,targetNext] at same;omega
  unfold read16
  rw [frame _ (by rw [location];omega) a b,frame _ (by rw [locationNext];omega) c e]

/-- Both stack writes in the real six-step prefix use the same temporary word. -/
theorem input_memory (before : State) (ss : before.segments .ss=0x7c0)
    (cs : before.segments .cs=keyboardSegment) :
    (privateKey before).memory=write16 (write16 before.memory
      (physical 0x7c0 (before.regs .sp-2)) inputSegment)
      (physical 0x7c0 (before.regs .sp-2)) keyboardSegment := by
  change write16 (write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-2)) inputSegment)
    (physical (before.segments .ss) (((before.regs .sp-2)+2)-2)) (before.segments .cs)=_
  rw [ss,cs,BitVec.sub_add_cancel]

end SectorLisp.X86.FirmwareKeyboardBootFrame
#print axioms SectorLisp.X86.FirmwareKeyboardBootFrame.boot_store
#print axioms SectorLisp.X86.FirmwareKeyboardBootFrame.private_store
#print axioms SectorLisp.X86.FirmwareKeyboardBootFrame.input_memory
