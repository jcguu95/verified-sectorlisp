import SectorLisp.X86.SymbolScanRep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144
/- Shared actual RAM fixes every nonempty NUL-delimited record and the final
   empty frontier. This is uniqueness of namespace representation; it neither
   assumes nor constructs a successful reader execution.
   Aided by Muse Spark and Codex. -/
theorem fullImage_symbol_name_length_unique {machine : State} {offset : Nat} {first second : List Byte}
    (left : SymbolName machine offset first) (right : SymbolName machine offset second) : first.length=second.length := by
  by_cases short : first.length<second.length
  · have nonzero := right.nonzero second[first.length] (List.getElem_mem short)
    exact False.elim (nonzero ((right.bytes first.length short).symm.trans left.terminator))
  · by_cases long : second.length<first.length
    · have nonzero := left.nonzero first[second.length] (List.getElem_mem long)
      exact False.elim (nonzero ((left.bytes second.length long).symm.trans right.terminator))
    · omega

theorem fullImage_symbol_name_unique {machine : State} {offset : Nat} {first second : List Byte}
    (left : SymbolName machine offset first) (right : SymbolName machine offset second) : first=second := by
  apply List.ext_getElem (fullImage_symbol_name_length_unique left right)
  intro index firstBound secondBound
  exact (left.bytes index firstBound).symm.trans (right.bytes index secondBound)

theorem fullImage_symbol_scan_unique {machine : State} {start firstFinish secondFinish : Nat}
    {first second : List (Nat × List Byte)}
    (left : SymbolScanRep machine start first firstFinish) (right : SymbolScanRep machine start second secondFinish) :
    first=second ∧ firstFinish=secondFinish := by
  induction first generalizing start firstFinish second secondFinish with
  | nil =>
    have leftEnd : start=firstFinish := by simpa only [initialSymbolChain,beq_iff_eq] using left.chain
    cases second with
    | nil =>
      have rightEnd : start=secondFinish := by simpa only [initialSymbolChain,beq_iff_eq] using right.chain
      exact ⟨rfl,leftEnd.symm.trans rightEnd⟩
    | cons first rest =>
      rcases first with ⟨offset,name⟩
      have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest secondFinish=true := by
        simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using right.chain
      have named := right.names offset name (by simp)
      have positive : 0<name.length := by cases name <;> simp_all
      have nonzero := named.1.nonzero name[0] (List.getElem_mem positive)
      have byte : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=name[0] := by
        simpa only [parsed.1,Nat.add_zero] using named.1.bytes 0 positive
      have zero : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=0 := by
        simpa only [leftEnd] using left.terminal
      exact False.elim (nonzero (byte.symm.trans zero))
  | cons head tail ih =>
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) tail firstFinish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using left.chain
    have named := left.names offset name (by simp)
    cases second with
    | nil =>
      have rightEnd : start=secondFinish := by simpa only [initialSymbolChain,beq_iff_eq] using right.chain
      have positive : 0<name.length := by cases name <;> simp_all
      have nonzero := named.1.nonzero name[0] (List.getElem_mem positive)
      have byte : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=name[0] := by
        simpa only [parsed.1,Nat.add_zero] using named.1.bytes 0 positive
      have zero : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=0 := by
        simpa only [rightEnd] using right.terminal
      exact False.elim (nonzero (byte.symm.trans zero))
    | cons other rest =>
      rcases other with ⟨otherOffset,otherName⟩
      have otherParsed : otherOffset=start ∧ initialSymbolChain (start+otherName.length+1) rest secondFinish=true := by
        simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using right.chain
      have otherNamed := right.names otherOffset otherName (by simp)
      have leftName : SymbolName machine start name := by simpa only [parsed.1] using named.1
      have rightName : SymbolName machine start otherName := by simpa only [otherParsed.1] using otherNamed.1
      have same := fullImage_symbol_name_unique leftName rightName
      subst otherName
      have leftTail : SymbolScanRep machine (start+name.length+1) tail firstFinish :=
        ⟨parsed.2,fun selected bytes member => left.names selected bytes (List.mem_cons_of_mem _ member),left.terminal,left.bounded⟩
      have rightTail : SymbolScanRep machine (start+name.length+1) rest secondFinish :=
        ⟨otherParsed.2,fun selected bytes member => right.names selected bytes (List.mem_cons_of_mem _ member),right.terminal,right.bounded⟩
      obtain ⟨tailSame,endSame⟩ := ih leftTail rightTail
      refine ⟨?_,endSame⟩
      rw [parsed.1,otherParsed.1,tailSame]

theorem fullImage_symbol_scan_memory_unique {before after : State} {start firstFinish secondFinish : Nat}
    {first second : List (Nat × List Byte)}
    (left : SymbolScanRep before start first firstFinish) (right : SymbolScanRep after start second secondFinish)
    (memory : after.memory=before.memory) (segment : after.segments .ds=before.segments .ds) :
    first=second ∧ firstFinish=secondFinish := by
  have other : SymbolScanRep before start second secondFinish := symbol_scan_frame right (by intro offset bound;rw [memory,segment])
  exact fullImage_symbol_scan_unique left other
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_symbol_name_length_unique
#print axioms SlispCompiler.Correctness.fullImage_symbol_name_unique
#print axioms SlispCompiler.Correctness.fullImage_symbol_scan_unique
#print axioms SlispCompiler.Correctness.fullImage_symbol_scan_memory_unique
