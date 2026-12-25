import SectorLisp.X86.OriginalFirmwareTransportKernelCheck
import SectorLisp.X86.FirmwareCounterstateKernelCheck

namespace SectorLisp.X86.FirmwareOriginalInhabited
open FirmwareOriginalTransport FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardQueueRam FirmwareKeyboardAnyCall FirmwareCompatibleInstanceDraft

/-- A physical image with the exact keyboard handler, both vectors, the
existing IRET-only PRINT profile, zero private cursor and one actual input key.
This checks that the firmware predicate admits a nonempty input queue. -/
def initialMemory (key : BiosKey) (point : Address) : Byte :=
  if 31744≤point.toNat ∧ point.toNat<32215 then
    BitVec.ofNat 8 (binaryByte (point.toNat-31744))
  else if 196608≤point.toNat ∧ point.toNat<196656 then
    BitVec.ofNat 8 (handlerByte (point.toNat-196608))
  else if point.toNat=91 then 48
  else if point.toNat=67 then 32
  else if point.toNat=131072 then 207
  else if point.toNat=524288 then key.ascii
  else if point.toNat=524289 then key.scan
  else 0

def initialState (key : BiosKey) : State where
  regs:=fun reg=>if reg=.sp then 600 else 0
  segments:=fun _=>0x7c0
  ip:=98
  flags:=⟨false,false,false,false,false,false,false,false,false⟩
  memory:=initialMemory key

def initialWorld (key : BiosKey) : BiosWorld:=⟨[key],[]⟩

private theorem lookup_bound (bytes : List Nat)
    (bounded : ∀ byte∈bytes,byte<256) : ∀ index : Nat,(bytes[index]?).getD 0<256 := by
  induction bytes with
  | nil => intro index;simp
  | cons head tail ih =>
    intro index
    cases index with
    | zero => simpa using bounded head (by simp)
    | succ index =>
      exact ih (fun byte member=>bounded byte (by simp [member])) index

theorem initial_handler (key : BiosKey) : HandlerCodeLoaded (initialMemory key) := by
  intro offset bound
  have small : offset<48 := by simpa only [program_length] using bound
  have location : (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat=196608+offset := by
    change (196608+offset%65536)%1048576=_
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have window : 196608≤(physical keyboardSegment (BitVec.ofNat 16 offset)).toNat ∧
      (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat<196656 := by rw [location];omega
  have index : (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat-196608=offset := by rw [location];omega
  have outside : ¬(31744≤(physical keyboardSegment (BitVec.ofNat 16 offset)).toNat ∧
      (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat<32215) := by rw [location];omega
  unfold initialMemory
  rw [ite_eq_right outside,ite_eq_left window,index]
  have bounded : ∀ byte∈programBytes,byte<256 := by
    intro byte member
    exact of_decide_eq_true ((List.all_eq_true.mp program_bytes_in_range) byte member)
  have width : handlerByte offset<256:=lookup_bound programBytes bounded offset
  exact Nat.mod_eq_of_lt width

theorem initial_code (key : BiosKey) : RuntimeCodeLoaded (initialState key) := by
  intro offset bound
  have location : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat]
    change 31744+offset%65536=_
    rw [Nat.mod_eq_of_lt (by omega)]
  have window : 31744≤(physical 0x7c0 (BitVec.ofNat 16 offset)).toNat ∧
      (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat<32215 := by rw [location];omega
  have index : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat-31744=offset := by rw [location];omega
  change (initialMemory key (physical 0x7c0 (BitVec.ofNat 16 offset))).toNat=binaryByte offset
  unfold initialMemory
  rw [ite_eq_left window,index]
  exact Nat.mod_eq_of_lt (FirmwareCounterstate.binaryByte_lt256 offset)

theorem nonempty_compatible (key : BiosKey) :
    RuntimeCodeLoaded (initialState key) ∧ OriginalCompatible (initialState key) (initialWorld key) ∧ (initialWorld key).keys≠[] := by
  refine ⟨initial_code key,⟨⟨⟨?_,initial_handler key,?_⟩,rfl⟩,?_⟩,by simp [initialWorld]⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro index next present
    cases index with
    | zero =>
      change some key=some next at present
      cases present
      rfl
    | succ index =>
      have impossible : (initialWorld key).keys[index+1]?=none := by simp [initialWorld]
      rw [impossible] at present
      cases present
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.X86.FirmwareOriginalInhabited
#print axioms SectorLisp.X86.FirmwareOriginalInhabited.nonempty_compatible
