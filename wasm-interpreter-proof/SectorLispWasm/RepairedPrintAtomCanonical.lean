import SectorLispWasm.RepairedPrintClearPointer

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The exact canonical pointer of original atomic PRINT's computed AX. Short
DX-dependent cases clear the decoded environment word; original returned aliases
are not equated with this pointer. -/
def atomPrintResult (arguments : Ptr) (name : List X86.Byte) (environment : Ptr) : Ptr :=
  if arguments=.atom 0 then
    if name=[] then clearPrintPointer (decodePrintWord (X86.encodePtr environment)) else .atom 3584
  else match name with
    | [] => .atom 0
    | [_] => clearPrintPointer (decodePrintWord (X86.encodePtr environment))
    | _::_::_ => .atom 3584

/-- ALL original atomic name lengths/argument markers compute a fitting live
canonical pointer with the exact AX encoding when the incoming environment is
live. Its width and liveness are conclusions, including short cell environments
and large aliases; neither arbitrary alias identity nor heap≤8192 is asserted. -/
theorem atom_print_result_correct {next : Nat} (arguments : Ptr) (name : List X86.Byte)
    (environment : Ptr) (live : X86.PtrInHeap next environment) :
    PrintResultFits (atomPrintResult arguments name environment) ∧
      X86.PtrInHeap next (atomPrintResult arguments name environment) ∧
      X86.encodePtr (atomPrintResult arguments name environment)=(atomPrintRegisters arguments name environment).ax := by
  obtain ⟨fits,valid,same⟩:=print_cleared_environment_pointer live
  by_cases empty : arguments=.atom 0
  · simp only [atomPrintResult,atom_print_registers_ax_cases,ite_eq_left empty]
    by_cases nameEmpty : name=[]
    · simp only [ite_eq_left nameEmpty];exact ⟨fits,valid,same⟩
    · simp only [ite_eq_right nameEmpty]
      exact ⟨by change 3584<32768;decide,by change 3584<32768;decide,rfl⟩
  · simp only [atomPrintResult,atom_print_registers_ax_cases,ite_eq_right empty]
    cases name with
    | nil => exact ⟨by change 0<32768;decide,by change 0<32768;decide,rfl⟩
    | cons first rest =>
      cases rest with
      | nil => exact ⟨fits,valid,same⟩
      | cons second rest => exact ⟨by change 3584<32768;decide,by change 3584<32768;decide,rfl⟩

/-- EVERY original atomic PRINT source, with EVERY original returned alias,
constructs complete actual Apply19/PRINT28 returning its COMPUTED canonical word.
The original tree derives target source, canonical width/liveness, and full
paired state/raw counters/memory/ordered I/O/input. Only initial representation
and original environment liveness remain explicit. The actual result is displayed
separately from mapped original alias identity; no full typed correspondence is
claimed, and no future target source/run or returned-fit premise is supplied. -/
theorem paired_precise_print_atom_canonical_word (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st actual out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {names : SourceNames} {offset : Nat}
    {arguments tail environment originalResult : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments (.atom offset) environment out originalResult events cost)
    (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail)) (environmentLive : X86.PtrInHeap st.data.next environment)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual events (cost+1) ceiling names fuel steps pending hits s caller m w dynamic) :
    ∃ name actualOut,names.spelling offset=some name ∧ PairedEvaluationState out actualOut sigma names ∧
      SavedPairMap st.data.next sigma sigma ∧
      RawRecordEvaluationResult env bounds b actualOut names
        (atomPrintResult (mapPtr sigma arguments) name (mapPtr sigma environment)) events (cost+1) ceiling
        (applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w := by
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨name,spelling,outRegisters,targetChild⟩:=paired_print_atom_arguments_registers (right:=actual) child sigma
  have mappedLive : X86.PtrInHeap actual.data.next (mapPtr sigma environment) := by
    cases environment with
    | atom symbol => exact environmentLive
    | cell index =>
      simpa only [mapPtr,X86.PtrInHeap,←paired.heap.nextEq] using
        (heap_pairing_cut paired.heap (Nat.le_refl _) index).mpr environmentLive
  obtain ⟨fits,valid,same⟩:=atom_print_result_correct (mapPtr sigma arguments) name (mapPtr sigma environment) mappedLive
  let result:=atomPrintResult (mapPtr sigma arguments) name (mapPtr sigma environment)
  have targetSource : PrintBuiltinCost browserPrintContext names.spelling actual (mapPtr sigma arguments)
      (.atom offset) (mapPtr sigma environment) (AssemblyPrinter.printedState actual requests) result events cost :=
    ⟨atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma environment),requests,
      targetChild,same.symm,valid,rfl,eventEq⟩
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    actual (AssemblyPrinter.printedState actual requests) names (mapPtr sigma arguments) (.atom offset)
    (mapPtr sigma tail) (mapPtr sigma environment) result events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨name,AssemblyPrinter.printedState actual requests,spelling,finalPair,fun _ _=>rfl,
    actions,s',m,w',pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

/-- ORIGINAL NamedPrintCost retains its metadata and unchanged names boundary
for ALL original atomic aliases/short cell environments while deriving the actual
canonical result and full paired/raw state. This is a raw-result observation
connection, not a claim of mapped original result identity or full all18 success. -/
theorem paired_precise_named_print_atom_canonical_word (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st actual out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {before after : SourceNames}
    {arguments tail environment originalResult : Ptr} {offset : Nat} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments (.atom offset) environment out originalResult events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail))
    (environmentLive : X86.PtrInHeap st.data.next environment)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic) :
    ∃ name actualOut,before.spelling offset=some name ∧ PairedEvaluationState out actualOut sigma after ∧
      SavedPairMap st.data.next sigma sigma ∧
      RawRecordEvaluationResult env bounds b actualOut after
        (atomPrintResult (mapPtr sigma arguments) name (mapPtr sigma environment)) events (cost+1) ceiling
        (applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w := by
  have symbolEq:=RepairedReader.builtin_print_symbol kind
  subst symbol
  obtain ⟨same,metadataSource,print⟩:=source
  subst after
  exact paired_precise_print_atom_canonical_word env bounds b printer bindings print found environmentLive
    ceiling fuel steps pending hits s m caller w dynamic paired inputs

/-- ALL original cell PRINT aliases construct the actual canonical returned word
and full paired/raw result. Original finite list constructors derive register
independence; canonical width/liveness are conclusions. No original alias fit,
incoming DX agreement, trace premise or future target source/run is supplied.
This does not assert mapped original alias identity. -/
theorem paired_precise_print_cell_canonical_word (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st actual out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {names : SourceNames} {address : Nat}
    {arguments tail environment originalResult : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments (.cell address) environment out originalResult events cost)
    (found : AssemblyLisp.fetch st arguments=some (.cell address,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual events (cost+1) ceiling names fuel steps pending hits s caller m w dynamic) :
    ∃ actualOut,PairedEvaluationState out actualOut sigma names ∧ SavedPairMap st.data.next sigma sigma ∧
      RawRecordEvaluationResult env bounds b actualOut names (decodePrintWord (X86.encodePtr originalResult))
        events (cost+1) ceiling (applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller)
        fuel steps s caller m w := by
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨ops,outRegisters,targetChild,before,middle,after,firstByte,secondByte,shape⟩:=
    paired_print_cell_arguments_trace paired.heap child
  have original : (runPrintRegisterOps ops ⟨28,X86.encodePtr environment⟩).ax=X86.encodePtr originalResult := by
    rw [←outRegisters];exact returned
  have stable:=congrArg AssemblyPrinter.PrintRegisters.ax
    (print_register_ops_two_characters before middle after firstByte secondByte
      ⟨28,X86.encodePtr (mapPtr sigma environment)⟩ ⟨28,X86.encodePtr environment⟩)
  rw [←shape] at stable
  obtain ⟨fits,valid,same⟩:=decode_print_pointer live
  have actualLive : X86.PtrInHeap actual.data.next (decodePrintWord (X86.encodePtr originalResult)) := by
    simpa only [←paired.heap.nextEq] using valid
  have targetSource : PrintBuiltinCost browserPrintContext names.spelling actual (mapPtr sigma arguments)
      (.cell (sigma address)) (mapPtr sigma environment) (AssemblyPrinter.printedState actual requests)
      (decodePrintWord (X86.encodePtr originalResult)) events cost :=
    ⟨runPrintRegisterOps ops ⟨28,X86.encodePtr (mapPtr sigma environment)⟩,requests,
      targetChild _,stable.trans (original.trans same.symm),actualLive,rfl,eventEq⟩
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    actual (AssemblyPrinter.printedState actual requests) names (mapPtr sigma arguments) (.cell (sigma address))
    (mapPtr sigma tail) (mapPtr sigma environment) (decodePrintWord (X86.encodePtr originalResult)) events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨AssemblyPrinter.printedState actual requests,finalPair,fun _ _=>rfl,
    actions,s',m,w',pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

/-- Exact actual PRINT value shape, separate from mapped original alias identity.
The original alias is retained in the cell word; atomic short cases display the
mapped environment's cleared word and its original source name. -/
def PrintObservedResult (names : SourceNames) (sigma : Nat → Nat) (first arguments environment originalResult result : Ptr) : Prop :=
  match first with
  | .atom offset => ∃ name,names.spelling offset=some name ∧
      result=atomPrintResult (mapPtr sigma arguments) name (mapPtr sigma environment)
  | .cell _ => result=decodePrintWord (X86.encodePtr originalResult)

/-- EVERY finite original PRINT tree, including every admitted returned alias,
both argument markers, atomic short cell-environment cases and all list forms,
constructs complete actual Apply19/PRINT28 with its exact observed value shape.
Returned width and target execution/source are conclusions. Initial common
representation and environment liveness remain explicit; full typed source
identity/all18/initialization/host correspondence are not claimed. -/
theorem paired_precise_print_raw_result (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st actual out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {names : SourceNames}
    {first arguments tail environment originalResult : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out originalResult events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail)) (environmentLive : X86.PtrInHeap st.data.next environment)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual events (cost+1) ceiling names fuel steps pending hits s caller m w dynamic) :
    ∃ actualOut result,PairedEvaluationState out actualOut sigma names ∧ SavedPairMap st.data.next sigma sigma ∧
      PrintResultFits result ∧ PrintObservedResult names sigma first arguments environment originalResult result ∧
      RawRecordEvaluationResult env bounds b actualOut names result events (cost+1) ceiling
        (applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w := by
  cases first with
  | atom offset =>
    obtain ⟨name,actualOut,spelling,final,saved,raw⟩:=paired_precise_print_atom_canonical_word
      env bounds b printer bindings source found environmentLive ceiling fuel steps pending hits s m caller w dynamic paired inputs
    have mappedLive : X86.PtrInHeap actual.data.next (mapPtr sigma environment) := by
      cases environment with
      | atom symbol => exact environmentLive
      | cell index =>
        simpa only [mapPtr,X86.PtrInHeap,←paired.heap.nextEq] using
          (heap_pairing_cut paired.heap (Nat.le_refl _) index).mpr environmentLive
    have fits:=(atom_print_result_correct (mapPtr sigma arguments) name (mapPtr sigma environment) mappedLive).1
    exact ⟨actualOut,_,final,saved,fits,⟨name,spelling,rfl⟩,raw⟩
  | cell address =>
    obtain ⟨actualOut,final,saved,raw⟩:=paired_precise_print_cell_canonical_word
      env bounds b printer bindings source found ceiling fuel steps pending hits s m caller w dynamic paired inputs
    exact ⟨actualOut,_,final,saved,decode_print_word_fits _,rfl,raw⟩

/-- ORIGINAL NamedPrintCost supplies its unchanged metadata/name boundary to the
complete raw PRINT result connection for every original alias/name/list form.
This preserves the full original scope and displays actual value separately;
it does not substitute raw observation correctness for typed all18 correctness. -/
theorem paired_precise_named_print_raw_result (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st actual out : AssemblyLisp.EvalState} {sigma : Nat → Nat} {before after : SourceNames}
    {first arguments tail environment originalResult : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments first environment out originalResult events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (environmentLive : X86.PtrInHeap st.data.next environment)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic) :
    ∃ actualOut result,PairedEvaluationState out actualOut sigma after ∧ SavedPairMap st.data.next sigma sigma ∧
      PrintResultFits result ∧ PrintObservedResult before sigma first arguments environment originalResult result ∧
      RawRecordEvaluationResult env bounds b actualOut after result events (cost+1) ceiling
        (applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment) caller) fuel steps s caller m w := by
  have symbolEq:=RepairedReader.builtin_print_symbol kind
  subst symbol
  obtain ⟨same,metadataSource,print⟩:=source
  subst after
  exact paired_precise_print_raw_result env bounds b printer bindings print found environmentLive
    ceiling fuel steps pending hits s m caller w dynamic paired inputs

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.atom_print_result_correct
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atom_canonical_word
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_named_print_atom_canonical_word
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_cell_canonical_word
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_raw_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_named_print_raw_result
