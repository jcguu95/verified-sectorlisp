import SectorLispWasm.RepairedPairedApplicationPrintTailHostFailure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

set_option maxHeartbeats 4000000

/-- Genuine ORIGINAL cell-valued QUOTE/NIL Evlis/alloc12 constructs its
4-tick value-list prefix, then the complete application20/Apply19/PRINT28
arbitrary finite ORIGINAL successful head and dotted tail host fault.
Neither child IH, future target source/run/failure nor successor raw state is
an input. All THREE raw stores/pair-map/earlier I/O/frames/pending contexts;
initial original source/old pointers/allocation/raw/fuel/capacities explicit. -/
theorem paired_precise_application_quote_print_dotted_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (arguments environment quoted rest head : Ptr) (quoteIndex index offset : Nat)
    (cellFound : st.data.heap index=some (head,.atom offset)) (tailDifferent : offset≠0) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell index,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell index)) (allocationBound : st.data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc st (.cell index) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 4 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 4+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedApplicationPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell index) (.atom 0))
      sigma names arguments environment (.cell st.data.next) [] headRequests headCost printed byte event true 4 fuel ceiling steps s caller m w := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st (.cell index) (.atom 0)) (.cell st.data.next)=
      some (.cell index,.atom 0) := by simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have existing : (AssemblyLisp.alloc st (.cell index) (.atom 0)).data.heap index=
      some (head,.atom offset) := by
    have differentIndex : index≠st.data.next := by change index<st.data.next at oldValue;omega
    simpa only [AssemblyLisp.alloc,Lisp.alloc,write,ite_eq_right differentIndex] using cellFound
  exact paired_precise_application_print_dotted_tail_host_limit_failure env bounds b printer bindings names names st
    (AssemblyLisp.alloc st (.cell index) (.atom 0)) arguments environment (.cell st.data.next)
    index offset head (.atom 0) existing tailDifferent [] 4 ceiling oldEnvironment valueList
    (paired_precise_evlis_single_quote env bounds b names effects st arguments environment quoted (.cell index) rest quoteIndex
      ceiling different found quote selected oldEnvironment oldValue allocationBound)
    middle headRequests headCost (by simpa [printMarkerRegisters] using headSource) printed byte tailName spelling event actual sigma fuel steps pending hits s m caller w dynamic
    paired inputs enough outputRoom eventRoom full

/-- Genuine ORIGINAL cell-valued QUOTE/NIL Evlis/alloc12 constructs its
4-tick value-list prefix, then the complete application20/Apply19/PRINT28
arbitrary finite ORIGINAL successful head and cons tail host fault.
Neither child IH, future target source/run/failure nor successor raw state is
an input. All THREE raw stores/pair-map/earlier I/O/frames/pending contexts;
initial original source/old pointers/allocation/raw/fuel/capacities explicit. -/
theorem paired_precise_application_quote_print_cons_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (arguments environment quoted rest head : Ptr) (quoteIndex index tailIndex offset : Nat) (cellTail : Ptr)
    (cellFound : st.data.heap index=some (head,.cell tailIndex))
    (tailFound : (AssemblyLisp.alloc st (.cell index) (.atom 0)).data.heap tailIndex=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell index,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell index)) (allocationBound : st.data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc st (.cell index) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 4 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 4+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedApplicationPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell index) (.atom 0))
      sigma names arguments environment (.cell st.data.next) [] headRequests headCost printed byte event false 4 fuel ceiling steps s caller m w := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st (.cell index) (.atom 0)) (.cell st.data.next)=
      some (.cell index,.atom 0) := by simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have existing : (AssemblyLisp.alloc st (.cell index) (.atom 0)).data.heap index=
      some (head,.cell tailIndex) := by
    have differentIndex : index≠st.data.next := by change index<st.data.next at oldValue;omega
    simpa only [AssemblyLisp.alloc,Lisp.alloc,write,ite_eq_right differentIndex] using cellFound
  exact paired_precise_application_print_cons_tail_host_limit_failure env bounds b printer bindings names names st
    (AssemblyLisp.alloc st (.cell index) (.atom 0)) arguments environment (.cell st.data.next)
    index tailIndex offset head cellTail (.atom 0) existing tailFound [] 4 ceiling oldEnvironment valueList
    (paired_precise_evlis_single_quote env bounds b names effects st arguments environment quoted (.cell index) rest quoteIndex
      ceiling different found quote selected oldEnvironment oldValue allocationBound)
    middle headRequests headCost (by simpa [printMarkerRegisters] using headSource) printed byte tailName spelling event actual sigma fuel steps pending hits s m caller w dynamic
    paired inputs enough outputRoom eventRoom full

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_cons_tail_host_limit_failure
