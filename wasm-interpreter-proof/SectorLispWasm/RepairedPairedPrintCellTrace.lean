import SectorLispWasm.RepairedPrintRegisterStability
import SectorLispWasm.NamedSourceCost

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Exact two-character shape, counting character operations rather than BIOS
events (one CR operation can emit both CR and LF). -/
def TwoPrintCharacters (ops : List PrintRegisterOp) : Prop :=
  ∃ before middle after first second,
    ops=before++(.character first::middle)++(.character second::after)

private theorem run_ops_append (left right : List PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (left++right) registers=runPrintRegisterOps right (runPrintRegisterOps left registers) := by
  induction left generalizing registers with
  | nil => rfl
  | cons op rest ih => simpa only [List.cons_append,runPrintRegisterOps] using ih (applyPrintRegisterOp op registers)

private theorem run_name_ops (name : List X86.Byte) (registers : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (namePrintRegisterOps name) registers=AssemblyPrinter.nameRegisters name registers := by
  induction name generalizing registers with
  | nil => rfl
  | cons byte rest ih =>
    simpa only [namePrintRegisterOps,List.map_cons,List.cons_append,runPrintRegisterOps,applyPrintRegisterOp,
      AssemblyPrinter.nameRegisters] using ih (AssemblyPrinter.putCharacter registers byte)

macro "paired_print_cell_trace_branches" paired:term : tactic => `(tactic| (
  next =>
    intro offset name registers found nonzero
    refine ⟨namePrintRegisterOps name,(run_name_ops name registers).symm,?_⟩
    intro initial
    rw [run_name_ops]
    exact .atom found nonzero
  next =>
    intro address registers out requests cost child ih
    obtain ⟨ops,same,all,two⟩:=ih
    exact ⟨ops,same,fun initial=>.cons (all initial)⟩
  next =>
    intro address head marker registers middle requests cost found child ih
    obtain ⟨ops,same,all⟩:=ih
    refine ⟨[.character marker]++ops++[.character 41],?_,?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←same]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.proper ((($paired).fields address head (.atom 0)).mp found)
          (all (AssemblyPrinter.putCharacter initial marker)))
    · exact ⟨[],ops,[],marker,41,rfl⟩
  next =>
    intro address head tail marker registers middle out headRequests tailRequests headCost tailCost
      found headSource tailSource ihHead ihTail
    obtain ⟨headOps,headSame,headAll⟩:=ihHead
    obtain ⟨tailOps,tailSame,tailAll,tailTwo⟩:=ihTail
    refine ⟨[.character marker]++headOps++tailOps,?_,?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←headSame,←tailSame]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.cons ((($paired).fields address head (.cell tail)).mp found)
          (headAll (AssemblyPrinter.putCharacter initial marker))
          (tailAll (runPrintRegisterOps headOps (AssemblyPrinter.putCharacter initial marker))))
    · obtain ⟨before,middle,after,first,second,shape⟩:=tailTwo
      exact ⟨[.character marker]++headOps++before,middle,after,first,second,by simp only [shape,List.append_assoc]⟩
  next =>
    intro address head tail marker registers middle tailOut headRequests tailRequests headCost tailCost
      found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headOps,headSame,headAll⟩:=ihHead
    obtain ⟨tailOps,tailSame,tailAll⟩:=ihTail
    refine ⟨[.character marker]++headOps++[.character 249]++tailOps++[.character 41],?_,?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←headSame,←tailSame]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.dotted ((($paired).fields address head (.atom tail)).mp found) nonzero
          (headAll (AssemblyPrinter.putCharacter initial marker))
          (tailAll (AssemblyPrinter.putCharacter
            (runPrintRegisterOps headOps (AssemblyPrinter.putCharacter initial marker)) 249)))
    · exact ⟨[],headOps,tailOps++[.character 41],marker,249,by simp only [List.nil_append,List.cons_append,List.append_assoc]⟩
))

/-- Every original finite proper/cell-tail/dotted list constructs an exact
register trace with TWO character operations. This shape follows from the source
constructors, not an event count or supplied target source/run. -/
theorem paired_print_list_two_character_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {address : Nat} {marker : X86.Byte}
    {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintListCost context left names address marker registers out requests cost) :
    ∃ ops, out=runPrintRegisterOps ops registers ∧
      (∀ initial,PrintListCost context right names (sigma address) marker initial
        (runPrintRegisterOps ops initial) requests cost) ∧ TwoPrintCharacters ops := by
  refine PrintListCost.rec
    (motive_1:=fun pointer registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintObjectCost context right names (mapPtr sigma pointer) initial (runPrintRegisterOps ops initial) requests cost)
    (motive_2:=fun address marker registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧
      (∀ initial,PrintListCost context right names (sigma address) marker initial (runPrintRegisterOps ops initial) requests cost) ∧ TwoPrintCharacters ops)
    ?_ ?_ ?_ ?_ ?_ source
  paired_print_cell_trace_branches paired

/-- Every original cell-object PRINT derives two characters, including arbitrary
nested proper/cell-tail/dotted objects and empty atom names. -/
theorem paired_print_cell_object_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {address : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context left names (.cell address) registers out requests cost) :
    ∃ ops,out=runPrintRegisterOps ops registers ∧
      (∀ initial,PrintObjectCost context right names (.cell (sigma address)) initial
        (runPrintRegisterOps ops initial) requests cost) ∧ TwoPrintCharacters ops := by
  cases source with
  | cons child =>
    obtain ⟨ops,same,all,two⟩:=paired_print_list_two_character_trace paired child
    exact ⟨ops,same,fun initial=>.cons (all initial),two⟩

/-- The original argument marker retains the source-derived two-character cell
trace for BOTH NIL/non-NIL arguments, without counting CR/LF as two operations. -/
theorem paired_print_cell_arguments_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {arguments : Ptr} {address : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context left names arguments (.cell address) registers out requests cost) :
    ∃ ops,out=runPrintRegisterOps ops registers ∧
      (∀ initial,PrintArgumentsCost context right names (mapPtr sigma arguments) (.cell (sigma address)) initial
        (runPrintRegisterOps ops initial) requests cost) ∧ TwoPrintCharacters ops := by
  cases source with
  | empty child =>
    obtain ⟨ops,same,all,two⟩:=paired_print_cell_object_trace paired child
    refine ⟨.character 13::ops,?_,?_,?_⟩
    · simpa only [runPrintRegisterOps,applyPrintRegisterOp] using same
    · intro initial;exact .empty (all (AssemblyPrinter.putCharacter initial 13))
    · obtain ⟨before,middle,after,first,second,shape⟩:=two
      exact ⟨.character 13::before,middle,after,first,second,by simp only [shape,List.cons_append]⟩
  | nonempty different child =>
    obtain ⟨ops,same,all,two⟩:=paired_print_cell_object_trace paired child
    have mapped : mapPtr sigma arguments≠.atom 0 := by
      cases arguments with
      | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
      | cell index => intro impossible;cases impossible
    exact ⟨ops,same,fun initial=>.nonempty mapped (all initial),two⟩

/-- ALL original finite cell PRINT rules construct full actual Apply19/PRINT28
and the precise paired result for a fitting original alias. Source constructors
derive two-character shape, target AX matching and mapped width; no DX agreement,
trace premise, child IH or future target source/run. Original non-fitting aliases
remain in the full Goal rather than being normalized or equated. -/
theorem paired_precise_print_cell (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st out : AssemblyLisp.EvalState} {names : SourceNames} {address : Nat}
    {arguments tail environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments (.cell address) environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (.cell address,tail)) (fits : PrintResultFits result)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out names names result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨ops,same,all,before,middle,after,firstByte,secondByte,shape⟩:=
    paired_print_cell_arguments_trace paired.heap child
  have original : (runPrintRegisterOps ops ⟨28,X86.encodePtr environment⟩).ax=X86.encodePtr result := by
    rw [←same];exact returned
  have small := print_register_ops_two_characters_ax_small before middle after firstByte secondByte
    (AssemblyPrinter.PrintRegisters.mk 28 (X86.encodePtr environment))
  rw [←shape,original] at small
  obtain ⟨symbol,equal⟩:=print_small_fitting_result_atom result fits small
  subst result
  have stable := congrArg AssemblyPrinter.PrintRegisters.ax
    (print_register_ops_two_characters before middle after firstByte secondByte
      ⟨28,X86.encodePtr (mapPtr sigma environment)⟩ ⟨28,X86.encodePtr environment⟩)
  rw [←shape] at stable
  have targetSource : PrintBuiltinCost browserPrintContext names.spelling actual (mapPtr sigma arguments)
      (.cell (sigma address)) (mapPtr sigma environment) (AssemblyPrinter.printedState actual requests) (.atom symbol) events cost :=
    ⟨runPrintRegisterOps ops ⟨28,X86.encodePtr (mapPtr sigma environment)⟩,requests,
      all _,stable.trans original,live,rfl,eventEq⟩
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    actual (AssemblyPrinter.printedState actual requests) names (mapPtr sigma arguments) (.cell (sigma address))
    (mapPtr sigma tail) (mapPtr sigma environment) (.atom symbol) events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨AssemblyPrinter.printedState actual requests,sigma,finalPair,fun _ _=>rfl,actions,s',m,w',
    pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

/-- ORIGINAL NamedPrintCost, with its own metadata and unchanged names boundary,
constructs complete precise paired cell PRINT. The original result-fit duty and
initial raw/host representation remain explicit; no refreshed metadata is substituted. -/
theorem paired_precise_evaluation_named_print_cell (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments tail environment result : Ptr} {address : Nat} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments (.cell address) environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (found : AssemblyLisp.fetch st arguments=some (.cell address,tail)) (fits : PrintResultFits result)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have symbolEq:=RepairedReader.builtin_print_symbol kind
  subst symbol
  obtain ⟨same,metadataSource,print⟩:=source
  subst after
  exact paired_precise_print_cell env bounds b printer bindings print found fits ceiling

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_two_character_trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_cell_object_trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_cell_arguments_trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_cell
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_cell
