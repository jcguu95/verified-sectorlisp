import SlispCompiler.Correctness.FullImageGetTokenSourceCharacter
import SectorLisp.X86.TokenScanBounds
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Protect the real stack-boundary word from scanner writes.
Aided by Muse Spark and Codex. -/
private theorem boot_word_above_write {before : State} {segment : Word} {offset : Word}
    (ds : before.segments .ds=0x7c0) (targetSegment : segment=0x7c0)
    (below : (before.regs .di).toNat<offset.toNat) (bounded : offset.toNat+1<65536) :
    physical (before.segments .ds) offset≠physical segment (before.regs .di) ∧
      physical (before.segments .ds) offset+1≠physical segment (before.regs .di) := by
  have point : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,physical_boot_toNat]
  have target : (physical segment (before.regs .di)).toNat=31744+(before.regs .di).toNat := by rw [targetSegment,physical_boot_toNat]
  have next : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  constructor
  · intro same;have numeric := congrArg BitVec.toNat same;rw [point,target] at numeric;omega
  · intro same;have numeric := congrArg BitVec.toNat same;rw [next,target] at numeric;omega

/-- A real STOSB below an upper boot word preserves both bytes of that word. -/
theorem fullImage_token_store_upper_word {before : State} {offset : Word}
    (ds : before.segments .ds=0x7c0) (es : before.segments .es=0x7c0)
    (below : (before.regs .di).toNat<offset.toNat) (bounded : offset.toNat+1<65536) :
    loadWord (getTokenStore before) .ds offset=loadWord before .ds offset := by
  have apart := boot_word_above_write ds es below bounded
  change read16 (getTokenStore before).memory (physical (before.segments .ds) offset)=_
  unfold loadWord read16
  rw [get_token_store_byte_frame apart.1,get_token_store_byte_frame apart.2]

/-- The actual NUL MOV[DI],BH below an upper boot word preserves it too;
this is independent of the value written and does not assume a NUL token. -/
theorem fullImage_token_terminate_upper_word {before : State} {offset : Word}
    (ds : before.segments .ds=0x7c0)
    (below : (before.regs .di).toNat<offset.toNat) (bounded : offset.toNat+1<65536) :
    loadWord (getTokenTerminate before) .ds offset=loadWord before .ds offset := by
  have apart := boot_word_above_write ds ds below bounded
  change read16 (getTokenTerminate before).memory (physical (before.segments .ds) offset)=_
  unfold loadWord read16
  rw [get_token_terminate_byte_frame apart.1,get_token_terminate_byte_frame apart.2]

/-- The actual keyboard/echo scratch is below SP and cannot change DS:FFFC. -/
theorem FullImageKeyboardMemoryFrame.stack_boundary_word {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat}
    (frame : FullImageKeyboardMemoryFrame before out)
    (pre : FullImageExecutionPre image semantic before limit reserve) :
    loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
  have ds := pre.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss=0x7c0 := (pre.stackSegment.trans pre.dataSegment.symm).trans ds
  have lower : 12≤(before.regs .sp).toNat := by have h := pre.room.lower;omega
  have outside : (before.regs .sp).toNat≤(0xfffc : Word).toNat := by
    have h := pre.room.upper;change (before.regs .sp).toNat≤65532;omega
  exact frame.boot_data_word ds ss lower (by decide) (Or.inr outside)

/-- Existing original finite-input bounds put the exact source token's NUL
strictly below65532, protecting DS:FFFC without a per-iteration frame oracle. -/
theorem fullImage_source_token_stack_boundary_bound {pending : Byte} {keys : List BiosKey}
    {result : TokenScanResult} {scratch : Nat}
    (room : scratch+keys.length+2<65534)
    (observed : scanToken pending [] keys=some result) :
    scratch+result.token.length<65532 := by
  have lengthBound := scan_token_length observed
  have consumed := scan_token_consumed observed
  simp only [List.length_nil,Nat.zero_add] at lengthBound
  omega

/-- Any live available-key domain has DI below65532 at the actual terminal
write. The key-list length supplies the necessary extra byte separation. -/
theorem FullImageTokenKeyboardDomain.available_stack_boundary_bound {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte} {keys : List BiosKey}
    (domain : FullImageTokenKeyboardDomain image semantic before limit reserve target scratch world cursor token keys.length)
    (available : 1≤keys.length) :
    (before.regs .di).toNat<65532 := by
  have bound : scratch+token.length<65532 := by have h := domain.room;omega
  rw [domain.destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact bound
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_token_store_upper_word
#print axioms SlispCompiler.Correctness.fullImage_token_terminate_upper_word
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.stack_boundary_word
#print axioms SlispCompiler.Correctness.fullImage_source_token_stack_boundary_bound
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.available_stack_boundary_bound
