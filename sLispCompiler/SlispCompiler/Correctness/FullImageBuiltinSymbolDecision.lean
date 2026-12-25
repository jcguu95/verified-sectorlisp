import SlispCompiler.Correctness.FullImageBuiltinCompareDecision

/- The actual bounded source symbol determines the AL byte and flags.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_builtin_symbol_al {symbol : Nat} {st : ArchitecturalState}
    (word : st.regs .ax=SectorLisp.X86.encodePtr (.atom symbol)) (bound : symbol≤50) :
    (SectorLisp.X86.readByteReg st .al).toNat=symbol := by
  simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
    Bool.false_eq_true,ite_false,Nat.div_one,word,SectorLisp.X86.encodePtr,BitVec.toNat_ofNat]
  omega

def FullImageBuiltinCompareSite.symbolTest (row : FullImageBuiltinCompareSite) (symbol : Nat) : Bool :=
  match row with
  | .cdr => decide (symbol<row.immediate.toNat)
  | _ => decide (symbol=row.immediate.toNat)

theorem fullImage_builtin_symbol_test (row : FullImageBuiltinCompareSite) {symbol : Nat} {st : ArchitecturalState}
    (word : st.regs .ax=SectorLisp.X86.encodePtr (.atom symbol)) (bound : symbol≤50) :
    row.sourceTest st=row.symbolTest symbol := by
  have al := fullImage_builtin_symbol_al word bound
  have equal (immediate : Byte) : (SectorLisp.X86.readByteReg st .al==immediate)=decide (symbol=immediate.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro same
      rw [←al,same]
    · intro same
      apply BitVec.eq_of_toNat_eq
      exact al.trans same
  cases row
  · exact equal _
  · exact equal _
  · exact equal _
  · change decide ((SectorLisp.X86.readByteReg st .al).toNat<_) = _
    rw [al]
    rfl

theorem fullImage_builtin_compare_arch_frame (row : FullImageBuiltinCompareSite) (st : ArchitecturalState) :
    SectorLisp.X86.PairlisControlFrame st (row.arch st) := by
  unfold FullImageBuiltinCompareSite.arch
  rw [←fullImage_short_branch_arch]
  unfold fullImageShortBranchArch ControlFlow.conditionalData
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end SlispCompiler.Correctness
