import SectorLispWasm.RepairedPairedPrintTraceResult

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

private theorem ops_append (left right : List PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (left++right) registers=runPrintRegisterOps right (runPrintRegisterOps left registers) := by
  induction left generalizing registers with
  | nil => rfl
  | cons op rest ih => simpa only [List.cons_append,runPrintRegisterOps] using ih (applyPrintRegisterOp op registers)

/-- Silent NUL clearing never affects DX; equal incoming DX produces equal final
DX through any exact source operations, even while AX differs. -/
theorem print_register_ops_dx_equal (ops : List PrintRegisterOp)
    (left right : AssemblyPrinter.PrintRegisters) (same : left.dx=right.dx) :
    (runPrintRegisterOps ops left).dx=(runPrintRegisterOps ops right).dx := by
  induction ops generalizing left right with
  | nil => exact same
  | cons op rest ih =>
    apply ih
    cases op with
    | character byte => rfl
    | clearLow => exact same

/-- Two source character operations erase dependence on BOTH incoming registers,
including arbitrary intervening silent NUL clears and further operations. -/
theorem print_register_ops_two_characters (before middle after : List PrintRegisterOp)
    (first second : X86.Byte) (left right : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (before++(.character first::middle)++(.character second::after)) left=
      runPrintRegisterOps (before++(.character first::middle)++(.character second::after)) right := by
  simp only [ops_append,runPrintRegisterOps,applyPrintRegisterOp]
  have dx := print_register_ops_dx_equal middle
    (AssemblyPrinter.putCharacter (runPrintRegisterOps before left) first)
    (AssemblyPrinter.putCharacter (runPrintRegisterOps before right) first) rfl
  have same : AssemblyPrinter.putCharacter
      (runPrintRegisterOps middle (AssemblyPrinter.putCharacter (runPrintRegisterOps before left) first)) second=
      AssemblyPrinter.putCharacter
      (runPrintRegisterOps middle (AssemblyPrinter.putCharacter (runPrintRegisterOps before right) first)) second := by
    simp only [AssemblyPrinter.putCharacter] at dx ⊢
    rw [dx]
  rw [same]

private theorem character_dx_small (registers : AssemblyPrinter.PrintRegisters) (byte : X86.Byte) :
    (AssemblyPrinter.putCharacter registers byte).dx.toNat<32768 := by
  simp only [AssemblyPrinter.putCharacter,BitVec.toNat_ofNat]
  have bound:=byte.isLt
  split <;> omega

private theorem clear_small (word : X86.Word) (small : word.toNat<32768) :
    (AssemblyPrinter.replaceLow word 0).toNat<32768 := by
  simp only [AssemblyPrinter.replaceLow,BitVec.toNat_ofNat]
  have zero : (0 : X86.Byte).toNat=0 := rfl
  rw [zero]
  omega

private theorem ops_small (ops : List PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters)
    (ax : registers.ax.toNat<32768) (dx : registers.dx.toNat<32768) :
    (runPrintRegisterOps ops registers).ax.toNat<32768 ∧
      (runPrintRegisterOps ops registers).dx.toNat<32768 := by
  induction ops generalizing registers with
  | nil => exact ⟨ax,dx⟩
  | cons op rest ih =>
    cases op with
    | character byte => exact ih _ dx (character_dx_small registers byte)
    | clearLow => exact ih _ (clear_small registers.ax ax) dx

private theorem ops_dx_small (ops : List PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters)
    (dx : registers.dx.toNat<32768) : (runPrintRegisterOps ops registers).dx.toNat<32768 := by
  induction ops generalizing registers with
  | nil => exact dx
  | cons op rest ih =>
    cases op with
    | character byte => exact ih _ (character_dx_small registers byte)
    | clearLow => exact ih _ dx

/-- After two source character operations, AX is in the atomic word range for
ANY incoming AX/DX. Silent clears and arbitrary further source operations keep
this bound; no bound on the heap or original returned aliases is asserted. -/
theorem print_register_ops_two_characters_ax_small (before middle after : List PrintRegisterOp)
    (first second : X86.Byte) (registers : AssemblyPrinter.PrintRegisters) :
    (runPrintRegisterOps (before++(.character first::middle)++(.character second::after)) registers).ax.toNat<32768 := by
  simp only [ops_append,runPrintRegisterOps,applyPrintRegisterOp]
  apply (ops_small after _ _ (character_dx_small _ second)).1
  exact ops_dx_small middle _ (character_dx_small _ first)

/-- A fitting original pointer with the trace's small AX is necessarily an atom.
Large aliased cells remain admitted by the original source when fitting is absent. -/
theorem print_small_fitting_result_atom (result : Ptr) (fits : PrintResultFits result)
    (small : (X86.encodePtr result).toNat<32768) : ∃ symbol,result=.atom symbol := by
  cases result with
  | atom symbol => exact ⟨symbol,rfl⟩
  | cell address =>
    change address<8192 at fits
    rw [X86.encodePtr,X86.encodeCell_toNat fits] at small
    omega

/-- A genuine original trace containing at least two character operations
constructs full actual Apply19/PRINT28 and the precise paired result for a fitting
ORIGINAL returned alias. Both target AX matching and target width are derived;
there is no DX agreement or mapped-encoding premise. Non-fitting original aliases
and short traces are not silently excluded from the overall interpreter Goal. -/
theorem paired_precise_print_two_character_trace (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {left right out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {names : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling left arguments first environment out result events cost)
    (found : AssemblyLisp.fetch left arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState left right sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds right events (cost+1) ceiling names fuel steps pending hits s caller m w dynamic) :
    ∃ ops,
      (runPrintRegisterOps ops ⟨28,X86.encodePtr environment⟩).ax=X86.encodePtr result ∧
      (PrintResultFits result →
        (∃ before middle after first second,
          ops=before++(.character first::middle)++(.character second::after)) →
        PairedEvaluationResult env bounds b left out sigma names result events (cost+1) ceiling
          (applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w) := by
  obtain ⟨ops,original,runIf⟩:=paired_precise_print_trace_result env bounds b printer bindings source found
    ceiling fuel steps pending hits s m caller w dynamic paired inputs
  refine ⟨ops,original,?_⟩
  intro fits ⟨before,middle,after,firstByte,secondByte,shape⟩
  have small := print_register_ops_two_characters_ax_small before middle after firstByte secondByte
    (AssemblyPrinter.PrintRegisters.mk 28 (X86.encodePtr environment))
  rw [←shape,original] at small
  obtain ⟨symbol,same⟩:=print_small_fitting_result_atom result fits small
  subst result
  apply runIf
  · have stable := congrArg AssemblyPrinter.PrintRegisters.ax
      (print_register_ops_two_characters before middle after firstByte secondByte
        ⟨28,X86.encodePtr (mapPtr sigma environment)⟩ ⟨28,X86.encodePtr environment⟩)
    rw [←shape] at stable
    exact stable.trans original
  · exact fits

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_dx_equal
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_two_characters
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_two_characters_ax_small
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_small_fitting_result_atom
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_two_character_trace
