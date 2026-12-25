import SlispCompiler.Correctness.FullImageInternCmpsbSourceEvents
import SectorLisp.X86.InternTokenMismatch
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual represented RAM names determine the retired CMPSB result.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_cmpsb_names_result {st out : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol) (es : st.segments .es=st.segments .ds)
    (bounded : tokenName.length+1<65536)
    (counter : st.regs .cx=BitVec.ofNat 16 (tokenName.length+1)) (forward : st.flags.direction=false)
    (actual : out=RuntimeCore.execute false (.base (.base .repeCmpsb)) 2 st) :
    ∃ consumed : Nat,0<consumed ∧ consumed≤tokenName.length+1 ∧
      out.regs .cx=BitVec.ofNat 16 (tokenName.length+1-consumed) ∧
      out.regs .si=st.regs .si+BitVec.ofNat 16 consumed ∧
      out.regs .di=st.regs .di+BitVec.ofNat 16 consumed ∧
      out.flags.zero=decide (tokenName=candidateName) ∧
      (tokenName=candidateName → consumed=tokenName.length+1) ∧
      (tokenName≠candidateName → consumed≤candidateName.length+1) := by
  have cxNat : (st.regs .cx).toNat=tokenName.length+1 := by
    rw [counter];simp only [BitVec.toNat_ofNat];omega
  have output : out=setIp (repeCmpsbLoop (tokenName.length+1) st) (st.ip+(2 : Word)) := by
    rw [actual];simp only [RuntimeCore.execute,LogicCore.execute,FullCore.execute,repeCmpsbData,cxNat]
    rfl
  by_cases same : tokenName=candidateName
  · have matching := intern_token_name_bytes_equal token (same.symm ▸ candidate) source destination es
    have data := repe_cmpsb_matching_loop (tokenName.length+1) st bounded forward counter matching
    refine ⟨tokenName.length+1,by omega,Nat.le_refl _,?_,?_,?_,?_,fun _ => rfl,?_⟩
    · rw [output];simpa [setIp] using data.1
    · rw [output];exact data.2.1
    · rw [output];exact data.2.2.1
    · have zero : out.flags.zero=true := by
        rw [output];change (repeCmpsbLoop (tokenName.length+1) st).flags.zero=true
        simpa only [ite_eq_right (by omega : tokenName.length+1≠0)] using data.2.2.2
      simpa only [same,decide_true] using zero
    · intro different;exact False.elim (different same)
  · obtain ⟨matched,inside,candidateBound,matching,different⟩ := intern_token_first_mismatch token candidate source destination es same
    have data := repe_cmpsb_mismatch_loop matched (tokenName.length+1) st inside bounded forward counter matching different
    refine ⟨matched+1,by omega,by omega,?_,?_,?_,?_,?_,fun _ => by omega⟩
    · rw [output];exact data.1
    · rw [output];exact data.2.1
    · rw [output];exact data.2.2.1
    · rw [output];simpa only [setIp,same,decide_false] using data.2.2.2
    · intro equal;exact False.elim (same equal)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_names_result
