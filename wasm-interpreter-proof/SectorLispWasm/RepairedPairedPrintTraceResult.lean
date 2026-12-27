import SectorLispWasm.RepairedPairedPrintRegisterTrace
import SectorLispWasm.RepairedPairedExactBase
import SectorLispWasm.RepairedRawPrintResult

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Printing the SAME requests preserves the full original/actual state pairing,
including the partial atomic record view; the heap map is unchanged. -/
theorem PairedEvaluationState.printed {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    {names : SourceNames} (paired : PairedEvaluationState left right sigma names)
    (requests : List X86.TeletypeRequest) :
    PairedEvaluationState (AssemblyPrinter.printedState left requests)
      (AssemblyPrinter.printedState right requests) sigma names := by
  exact ⟨paired.heap,paired.cache,by simp only [AssemblyPrinter.printedState,paired.world],
    paired.included,paired.atoms⟩

/-- The original source constructs its exact register trace at arbitrary current
heap pairing. The only remaining returned-value duty is the displayed AX equality:
no target source or future execution is assumed, and no original alias is erased. -/
theorem paired_print_builtin_trace_result {left right out : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names left arguments first environment out result events cost) :
    ∃ ops requests,
      out=AssemblyPrinter.printedState left requests ∧ events=requests.map X86.BiosEvent.teletype ∧
      (runPrintRegisterOps ops ⟨28,X86.encodePtr environment⟩).ax=X86.encodePtr result ∧
      ((runPrintRegisterOps ops ⟨28,X86.encodePtr (mapPtr sigma environment)⟩).ax=
        X86.encodePtr (mapPtr sigma result) →
        PrintBuiltinCost context names right (mapPtr sigma arguments) (mapPtr sigma first)
          (mapPtr sigma environment) (AssemblyPrinter.printedState right requests) (mapPtr sigma result) events cost) := by
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨ops,same,all⟩:=paired_print_arguments_register_trace paired child
  refine ⟨ops,requests,outEq,eventEq,by rw [←same];exact returned,?_⟩
  intro matched
  refine ⟨runPrintRegisterOps ops ⟨28,X86.encodePtr (mapPtr sigma environment)⟩,requests,
    all _,matched,?_,rfl,eventEq⟩
  cases result with
  | atom symbol => exact live
  | cell address =>
    simpa only [mapPtr,X86.PtrInHeap,←paired.nextEq] using (heap_pairing_cut paired (Nat.le_refl _) address).mpr live

/-- A genuine original PRINT tree generates its register trace, then constructs
complete actual Apply19/PRINT28 and the SAME precise paired result once the explicit
trace AX match and mapped alias width hold. No incoming DX agreement, child IH,
future target PRINT source/run or input-fuel reserve is used. Every original alias
is kept in the statement; the two encoding duties are not claimed automatically. -/
theorem paired_precise_print_trace_result (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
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
      ((runPrintRegisterOps ops ⟨28,X86.encodePtr (mapPtr sigma environment)⟩).ax=
        X86.encodePtr (mapPtr sigma result) → PrintResultFits (mapPtr sigma result) →
        PairedEvaluationResult env bounds b left out sigma names result events (cost+1) ceiling
          (applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w) := by
  obtain ⟨ops,requests,outEq,eventEq,originalAX,target⟩:=paired_print_builtin_trace_result paired.heap source
  refine ⟨ops,originalAX,?_⟩
  intro matched fits
  have targetSource:=target matched
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    right (AssemblyPrinter.printedState right requests) names (mapPtr sigma arguments) (mapPtr sigma first)
    (mapPtr sigma tail) (mapPtr sigma environment) (mapPtr sigma result) events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨AssemblyPrinter.printedState right requests,sigma,finalPair,fun _ _=>rfl,actions,s',m,w',
    pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.printed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_builtin_trace_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_trace_result
