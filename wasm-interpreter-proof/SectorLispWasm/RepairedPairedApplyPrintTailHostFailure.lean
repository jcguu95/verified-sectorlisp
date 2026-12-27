import SectorLispWasm.RepairedRawApplyPrintTailHostFailure
import SectorLispWasm.RepairedPairedPrintCellTrace

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- ANY finite ORIGINAL head derives a target head with the SAME requests/cost
at any current paired heap and ANY incoming registers. The output registers
are constructed, never assumed equal; empty atom names and nested lists remain.
No target source/run, DX agreement, register stability or alias width premise. -/
theorem paired_print_object_head_source {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context left names pointer registers out requests cost)
    (initial : AssemblyPrinter.PrintRegisters) :
    ∃ middle, PrintObjectCost context right names (mapPtr sigma pointer) initial middle requests cost := by
  cases source with
  | atom found nonzero => exact ⟨_,.atom found nonzero⟩
  | cons child =>
    obtain ⟨ops,_,all,_⟩:=paired_print_list_two_character_trace paired child
    exact ⟨_,.cons (all initial)⟩

/-- A current ORIGINAL finite head/fetch and arbitrary paired raw heap
construct the SAME full actual Apply19/PRINT28 dotted tail host failure,
using the actual mapped-environment registers. ANY original finite head,
empty names/nested lists and arbitrary pairing remain; no target source/run,
DX agreement, fitting alias, future failure or successor state. Both FULL raw
head-fault states/exact counters/earlier I/O/frames/pending contexts survive.
Initial original pairing/raw/fuel/separate capacities/no mutations explicit. -/
theorem paired_raw_apply_print_original_head_dotted_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (st actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (arguments environment : Ptr) (index : Nat) (head : Ptr) (offset : Nat)
    (argumentTail : Ptr) (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : st.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (argumentFound : AssemblyLisp.fetch st arguments=some (.cell index,argumentTail))
    (headSource : PrintObjectCost browserPrintContext st names.spelling head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names.spelling offset=some (printed++byte::tailName))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (state : RawRecordEvaluationState env bounds actual names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if mapPtr sigma arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if mapPtr sigma arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w (mapPtr sigma arguments)).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w (mapPtr sigma arguments)).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w (mapPtr sigma arguments)).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w (mapPtr sigma arguments)).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds actual names (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) pending hits s1 m dynamic ∧
      PrintEffects w w1 ((if mapPtr sigma arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      RawRecordEvaluationState env bounds actual names (fuel-(headCost+3)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+2)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller,w⟩ fault := by
  have cellFetch : AssemblyLisp.fetch st (.cell index)=some (head,.atom offset) := found
  have actualCell : actual.data.heap (sigma index)=some (mapPtr sigma head,.atom offset) :=
    paired_original_fetch paired.heap paired.included paired.atoms state cellFetch
  have actualArgument:=paired_original_fetch paired.heap paired.included paired.atoms state argumentFound
  obtain ⟨middle1,head1⟩:=paired_print_object_head_source paired.heap headSource
    (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr (mapPtr sigma environment)⟩ (mapPtr sigma arguments)) 40)
  exact raw_apply_print_original_head_dotted_host_limit_failure env bounds printer b bindings actual names
    (mapPtr sigma arguments) (mapPtr sigma environment) (sigma index) (mapPtr sigma head) offset (mapPtr sigma argumentTail) middle1 headRequests headCost
    actualCell different actualArgument head1 printed byte tailName event spelling
    fuel steps pending hits s m caller w dynamic state instanceEq enough noMutations markerOutput markerEvents outputRoom eventRoom full

/-- A current ORIGINAL finite head/fetch and arbitrary paired raw heap
construct the SAME full actual Apply19/PRINT28 cons tail host failure,
using the actual mapped-environment registers. ANY original finite head,
empty names/nested lists and arbitrary pairing remain; no target source/run,
DX agreement, fitting alias, future failure or successor state. Both FULL raw
head-fault states/exact counters/earlier I/O/frames/pending contexts survive.
Initial original pairing/raw/fuel/separate capacities/no mutations explicit. -/
theorem paired_raw_apply_print_original_head_cons_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (st actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames) (arguments environment : Ptr)
    (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (argumentTail : Ptr) (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : st.data.heap index=some (head,.cell tailIndex))
    (tailFound : st.data.heap tailIndex=some (.atom offset,tail))
    (argumentFound : AssemblyLisp.fetch st arguments=some (.cell index,argumentTail))
    (headSource : PrintObjectCost browserPrintContext st names.spelling head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names.spelling offset=some (printed++byte::tailName))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (state : RawRecordEvaluationState env bounds actual names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if mapPtr sigma arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if mapPtr sigma arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w (mapPtr sigma arguments)).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w (mapPtr sigma arguments)).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w (mapPtr sigma arguments)).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w (mapPtr sigma arguments)).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds actual names (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) pending hits s1 m dynamic ∧
      PrintEffects w w1 ((if mapPtr sigma arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      RawRecordEvaluationState env bounds actual names (fuel-(headCost+3)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+3)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) caller,w⟩ fault := by
  have cellFetch : AssemblyLisp.fetch st (.cell index)=some (head,.cell tailIndex) := found
  have actualCell : actual.data.heap (sigma index)=some (mapPtr sigma head,.cell (sigma tailIndex)) :=
    paired_original_fetch paired.heap paired.included paired.atoms state cellFetch
  have tailFetch : AssemblyLisp.fetch st (.cell tailIndex)=some (.atom offset,tail) := tailFound
  have actualTail : actual.data.heap (sigma tailIndex)=some (.atom offset,mapPtr sigma tail) :=
    paired_original_fetch paired.heap paired.included paired.atoms state tailFetch
  have actualArgument:=paired_original_fetch paired.heap paired.included paired.atoms state argumentFound
  obtain ⟨middle1,head1⟩:=paired_print_object_head_source paired.heap headSource
    (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr (mapPtr sigma environment)⟩ (mapPtr sigma arguments)) 40)
  exact raw_apply_print_original_head_cons_host_limit_failure env bounds printer b bindings actual names
    (mapPtr sigma arguments) (mapPtr sigma environment) (sigma index) (sigma tailIndex) (mapPtr sigma head) (mapPtr sigma tail) offset (mapPtr sigma argumentTail) middle1 headRequests headCost
    actualCell actualTail actualArgument head1 printed byte tailName event spelling
    fuel steps pending hits s m caller w dynamic state instanceEq enough noMutations markerOutput markerEvents outputRoom eventRoom full

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_head_source
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_raw_apply_print_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_raw_apply_print_original_head_cons_host_limit_failure
