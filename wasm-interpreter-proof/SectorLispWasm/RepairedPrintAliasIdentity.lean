import SectorLispWasm.RepairedRawPrintWordSimulation
import SectorLispWasm.RepairedRawPrimitives

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The decoded AX pointer equals an original admitted alias exactly when that
alias is already canonical. This characterizes the existing width duty instead
of assuming every original alias satisfies it. -/
theorem print_alias_identity_iff {next : Nat} {pointer : Ptr} (valid : X86.PtrInHeap next pointer) :
    decodePrintWord (X86.encodePtr pointer)=pointer ↔ PrintResultFits pointer := by
  obtain ⟨fits,live,same⟩ := decode_print_pointer valid
  constructor
  · intro identity;rw [identity] at fits;exact fits
  · intro originalFits;exact print_result_unique fits originalFits same

/-- All typed EQ probes are preserved by PRINT word decoding exactly when the
original alias is canonical. Word equality alone is not an EQ congruence. -/
theorem print_alias_eq_probes_iff {next : Nat} {pointer : Ptr} (valid : X86.PtrInHeap next pointer) :
    (∀ probe : Ptr, AssemblyLisp.eqResult (decodePrintWord (X86.encodePtr pointer)) probe=
      AssemblyLisp.eqResult pointer probe) ↔ PrintResultFits pointer := by
  constructor
  · intro agreement
    apply (print_alias_identity_iff valid).1
    by_cases same : decodePrintWord (X86.encodePtr pointer)=pointer
    · exact same
    · have observed := agreement pointer
      simp [AssemblyLisp.eqResult,AssemblyLisp.truth,same] at observed
  · intro fits
    rw [(print_alias_identity_iff valid).2 fits]
    intro probe;rfl

/-- ATOM preservation is weaker than identity preservation: a large cell alias
retains its tag only if its actual AX word is still in the cell half of the ABI. -/
theorem print_alias_atom_iff {next : Nat} {pointer : Ptr} (valid : X86.PtrInHeap next pointer) :
    AssemblyLisp.atomResult (decodePrintWord (X86.encodePtr pointer))=AssemblyLisp.atomResult pointer ↔
      (∃ symbol : Nat, pointer=.atom symbol) ∨
      (∃ index : Nat, pointer=.cell index ∧ 32768≤(X86.encodePtr pointer).toNat) := by
  cases pointer with
  | atom symbol =>
    have same := (print_alias_identity_iff valid).2 (show PrintResultFits (.atom symbol) from valid)
    rw [same]
    simp
  | cell index =>
    by_cases atom : (X86.encodePtr (.cell index)).toNat<32768
    · simp [decodePrintWord,atom,AssemblyLisp.atomResult,AssemblyLisp.truth,show ¬32768≤(X86.encodePtr (.cell index)).toNat by omega]
    · simp [decodePrintWord,atom,AssemblyLisp.atomResult,show 32768≤(X86.encodePtr (.cell index)).toNat by omega]

/-- Construct complete actual EQ Apply19 after storing the canonical PRINT word
as both operands. It returns truth with exact tick/host effects; the original
noncanonical alias compared to that same probe returns NIL. This is a concrete
failure of word-only EQ transport, not an initialized whole-program claim. -/
theorem raw_eq_observes_print_alias (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment pointer rest tail : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (valid : X86.PtrInHeap st.data.next pointer) (noncanonical : ¬PrintResultFits pointer)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (decodePrintWord (X86.encodePtr pointer),rest))
    (secondFound : AssemblyLisp.fetch st rest=some (decodePrintWord (X86.encodePtr pointer),tail)) :
    AssemblyLisp.eqResult pointer (decodePrintWord (X86.encodePtr pointer))=.atom 0 ∧
    ∃ actions, BrowserRun b actions ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 (runtimeWord AssemblyLisp.truth)],hitWorld w 11⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧ EvaluationEffects w (hitWorld w 11) [] := by
  have different : pointer≠decodePrintWord (X86.encodePtr pointer) := by
    intro same;exact noncanonical ((print_alias_identity_iff valid).1 same.symm)
  refine ⟨by simp [AssemblyLisp.eqResult,different],?_⟩
  obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_eq_correct env bounds st names fuel steps pending hits
    s m caller b w dynamic symbol arguments environment (decodePrintWord (X86.encodePtr pointer)) rest
    state positive instanceEq kind found (decodePrintWord (X86.encodePtr pointer)) tail secondFound
  exact ⟨actions,by simpa only [AssemblyLisp.eqResult,ite_true] using run,post,effects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.print_alias_identity_iff
#print axioms SectorLisp.WasmBridge.RepairedReader.print_alias_eq_probes_iff
#print axioms SectorLisp.WasmBridge.RepairedReader.print_alias_atom_iff
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_eq_observes_print_alias
