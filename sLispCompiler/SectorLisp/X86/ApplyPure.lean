import SectorLisp.X86.ApplyAtom
import SectorLisp.X86.ApplyCar
import SectorLisp.X86.ApplyCdr
import SectorLisp.X86.ApplyEq
import SectorLisp.X86.ApplyCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Exact counts of complete actual Apply334 paths for the five pure primitive
branches, including initial TEST/JNS, current argument reads and caller RET.
Other branches have separate machine proof obligations. -/
def pureApplyInstructionCount (symbol : Nat) : Nat :=
  match AssemblyLisp.builtinKind symbol with
  | .atom => 10
  | .car => 14
  | .cdr => 17
  | .eq => 21
  | .cons => 23
  | _ => 0

/-- The exact whole-word/byte dispatch singles out ATOM50 and CAR34. CDR and
EQ retain all their real noncanonical interval tags in the later theorem. -/
theorem pure_builtin_singleton_tags (symbol : Nat) :
    (AssemblyLisp.builtinKind symbol = .atom → symbol=50) ∧
    (AssemblyLisp.builtinKind symbol = .car → symbol=34) := by
  by_cases high : 50 < symbol
  · simp [AssemblyLisp.builtinKind,high]
  by_cases atom : symbol=50
  · simp [AssemblyLisp.builtinKind,high,atom]
  by_cases printing : symbol=28
  · simp [AssemblyLisp.builtinKind,high,atom,printing]
  by_cases reading : symbol=23
  · simp [AssemblyLisp.builtinKind,high,atom,printing,reading]
  by_cases car : symbol=34
  · simp [AssemblyLisp.builtinKind,high,atom,printing,reading,car]
  by_cases low : symbol<42
  · simp [AssemblyLisp.builtinKind,high,atom,printing,reading,car,low]
  by_cases cons : symbol=42
  · simp [AssemblyLisp.builtinKind,high,atom,printing,reading,car,low,cons]
  · simp [AssemblyLisp.builtinKind,high,atom,printing,reading,car,low,cons]

/-- Primitive base cases of the simultaneous machine refinement induction.
The input is the existing full assembly Apply derivation, not a replacement
semantic relation or a primitive output oracle. Its constructor supplies each
current argument read and exact result. The machine proof establishes an
actual terminating trace and full Apply post for every admitted trace at the
derived count, including all independent TEST/XOR AF choices and noncanonical
CDR/EQ tags. CONS uses actual allocation with explicit room/stack/segment
resources. READ/PRINT/named recursion remain separate constructor obligations;
this lemma does not settle their semantics, BIOS events or the mutual theorem. -/
theorem apply_pure_derivation_refines {effects : AssemblyLisp.PrimitiveEffects}
    {semantic output : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol ≠ .resolve)
    (notRead : AssemblyLisp.builtinKind symbol ≠ .read)
    (notPrint : AssemblyLisp.builtinKind symbol ≠ .print)
    (rep : EvalMemoryRep semantic st)
    (operatorWord : st.regs .ax = encodePtr (.atom symbol))
    (argumentsWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (bx : st.regs .bx = 2) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (room : semantic.data.next+1 < 8192) :
    ∃ out : State, ArchitectureCore.Steps (pureApplyInstructionCount symbol) st out ∧
      ApplyProcedurePost semantic output st out result ∧
      (∀ actual, ArchitectureCore.Steps (pureApplyInstructionCount symbol) st actual →
        ApplyProcedurePost semantic output st actual result) := by
  cases derivation with
  | resolve tag lookup recursive => exact False.elim (notResolve tag)
  | read tag first effect => exact False.elim (notRead tag)
  | print tag first effect => exact False.elim (notPrint tag)
  | atom tag first =>
    have same := (pure_builtin_singleton_tags symbol).1 tag
    subst symbol
    have run := apply_atom_execution rep first operatorWord argumentsWord code entry upper false false false
    refine ⟨applyAtomRun false false false st,?_,run.2,?_⟩
    · simpa [pureApplyInstructionCount,AssemblyLisp.builtinKind] using run.1
    · intro actual observed
      have trace : ArchitectureCore.Steps 10 st actual := by
        simpa [pureApplyInstructionCount,AssemblyLisp.builtinKind] using observed
      exact apply_atom_actual_post rep first operatorWord argumentsWord code entry upper trace
  | car tag first current =>
    have same := (pure_builtin_singleton_tags symbol).2 tag
    subst symbol
    have run := apply_car_execution rep first current operatorWord argumentsWord code entry upper false
    refine ⟨applyCarRun false st,?_,run.2,?_⟩
    · simpa [pureApplyInstructionCount,AssemblyLisp.builtinKind] using run.1
    · intro actual observed
      have trace : ArchitectureCore.Steps 14 st actual := by
        simpa [pureApplyInstructionCount,AssemblyLisp.builtinKind] using observed
      exact apply_car_actual_post rep first current operatorWord argumentsWord code entry upper trace
  | cdr tag first current =>
    have run := apply_cdr_execution rep first current operatorWord argumentsWord tag forward code entry upper false
    refine ⟨applyCdrRun false st,?_,run.2,?_⟩
    · simpa only [pureApplyInstructionCount,tag] using run.1
    · intro actual observed
      have trace : ArchitectureCore.Steps 17 st actual := by
        simpa only [pureApplyInstructionCount,tag] using observed
      exact apply_cdr_actual_post rep first current operatorWord argumentsWord tag forward code entry upper trace
  | eq tag first second =>
    have run := apply_eq_execution rep first second tag operatorWord argumentsWord bx code entry upper false false false
    refine ⟨applyEqRun false false false st,?_,run.2,?_⟩
    · simpa only [pureApplyInstructionCount,tag] using run.1
    · intro actual observed
      have trace : ArchitectureCore.Steps 21 st actual := by
        simpa only [pureApplyInstructionCount,tag] using observed
      exact apply_eq_actual_post rep first second tag operatorWord argumentsWord bx code entry upper trace
  | cons tag first second =>
    obtain ⟨out,run,post,logical,allActual⟩ := apply_cons_procedure_refines (environment := environment) effects rep first second tag
      operatorWord argumentsWord room bx cs ss lower upper code entry
    refine ⟨out,?_,post,?_⟩
    · simpa only [pureApplyInstructionCount,tag] using run
    · intro actual observed
      have trace : ArchitectureCore.Steps 23 st actual := by
        simpa only [pureApplyInstructionCount,tag] using observed
      exact allActual actual trace

end SectorLisp.X86

#print axioms SectorLisp.X86.pure_builtin_singleton_tags
#print axioms SectorLisp.X86.apply_pure_derivation_refines
