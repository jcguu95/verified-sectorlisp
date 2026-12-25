import SlispCompiler.Correctness.FullImagePairlisFirstConsCallContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisPrep4Arch (st : State) : State :=
  fullImagePairlisFirstConsCallArch (fullImagePairlisMovArch true (fullImagePairlisMovArch false (gcFresh308After st)))

/-- Source-derived first Cons arguments and real saved parameter tail. -/
structure FullImagePairlisConsEntryPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : State) (limit reserve : Nat) (p ps q qs environment : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve environment
  entry : out.ip = 240
  argumentCar : out.regs .ax = encodePtr q
  parameterCar : out.regs .di = encodePtr p
  argumentTail : out.regs .si = encodePtr qs
  parameterTail : loadWord out .ss (out.regs .sp+2) = encodePtr ps
  returnWord : loadWord out .ss (out.regs .sp) = 358
  stack : out.regs .sp = before.regs .sp-2-2
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Both stack writes preserve every original caller word. The common
representation derives separation and bounds for the second write. -/
theorem fullImage_pairlis_prep4_source {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat}
    {parameters arguments p ps q qs environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 4+childReserve ≤ reserve) (entry : st.ip = 349)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentField : st.regs .si = encodePtr arguments+2) (argumentCar : st.regs .ax = encodePtr q) :
    FullImagePairlisConsEntryPost image semantic st (fullImagePairlisPrep4Arch st) limit childReserve p ps q qs environment := by
  let first := gcFresh308After st
  let second := fullImagePairlisMovArch false first
  let third := fullImagePairlisMovArch true second
  have common1 : FullImageCallPre image semantic first limit (2+childReserve) environment :=
    fullImage_pairlis_push_resources compiled pre (by omega)
  have common2 : FullImageCallPre image semantic second limit (2+childReserve) environment :=
    fullImage_pairlis_mov_resources false common1
  have common3 : FullImageCallPre image semantic third limit (2+childReserve) environment :=
    fullImage_pairlis_mov_resources true common2
  have common4 := fullImage_pairlis_first_cons_call_resources compiled common3 (by omega : 2+childReserve ≤ 2+childReserve)
  have sp3 : third.regs .sp = st.regs .sp-2 := rfl
  have saved : loadWord third .ss (third.regs .sp) = encodePtr ps := by
    change loadWord (fullImagePairlisMovArch true second) .ss (first.regs .sp) = _
    rw [fullImage_pairlis_mov_caller_word,fullImage_pairlis_mov_caller_word]
    exact (fullImage_pairlis_push_saved_value st).trans
      (fullImage_pairlis_push_value pre.representation.runtime.evaluation parameterCell parameterWord pre.bx)
  have pword := fullImage_pairlis_mov_parameter_value common1.representation.runtime.evaluation parameterCell
    (show first.regs .di = encodePtr parameters from parameterWord)
  have qsword := fullImage_pairlis_mov_argument_value common2.representation.runtime.evaluation argumentCell
    (show second.regs .si = encodePtr arguments+2 from argumentField)
  have ss3 : third.segments .ss = 0x7c0 := by
    rw [common3.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower3 : 2 ≤ (third.regs .sp).toNat := by have := common3.room.lower;omega
  have words (offset : Word) (above : (third.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
      loadWord (fullImagePairlisPrep4Arch st) .ss offset = loadWord third .ss offset :=
    fullImage_pairlis_first_cons_call_caller_word ss3 lower3 common3.room.upper above bounded
  have tail : loadWord (fullImagePairlisPrep4Arch st) .ss ((fullImagePairlisPrep4Arch st).regs .sp+2) = encodePtr ps := by
    have offset : (fullImagePairlisPrep4Arch st).regs .sp+2 = third.regs .sp := by
      change third.regs .sp-2+2 = third.regs .sp
      exact BitVec.sub_add_cancel _ _
    rw [offset]
    exact (words _ (Nat.le_refl _) common3.room.upper).trans saved
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2 ≤ (st.regs .sp).toNat := by have := pre.room.lower;omega
  have decrement : (third.regs .sp).toNat = (st.regs .sp).toNat-2 := by rw [sp3];exact word_decrement_toNat _ 2 lower
  have callers (offset : Word) (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
      loadWord (fullImagePairlisPrep4Arch st) .ss offset = loadWord st .ss offset := by
    rw [words offset (by rw [decrement];omega) bounded]
    change loadWord (fullImagePairlisMovArch true second) .ss offset = _
    rw [fullImage_pairlis_mov_caller_word,fullImage_pairlis_mov_caller_word]
    exact fullImage_pairlis_push_caller_word ss lower pre.room.upper above bounded
  have callEntry : third.ip = 355 := by change st.ip+2+2+2 = 355;rw [entry];rfl
  have realReturn : loadWord (fullImagePairlisPrep4Arch st) .ss ((fullImagePairlisPrep4Arch st).regs .sp) = 358 := by
    change read16 (fullImagePairlisFirstConsCallWorld third) (fullImagePairlisFirstConsCallAddress third) = 358
    rw [fullImagePairlisFirstConsCallWorld,write16_at,callEntry];rfl
  refine ⟨common4,?_,?_,?_,?_,tail,realReturn,rfl,callers⟩
  · change third.ip+3+0xff8a = 240;rw [callEntry];rfl
  · exact argumentCar
  · exact pword
  · exact qsword

end SlispCompiler.Correctness
