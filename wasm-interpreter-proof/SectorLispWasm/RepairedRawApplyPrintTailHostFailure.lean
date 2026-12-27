import SectorLispWasm.RepairedApplyPrintTailHostFailure

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Current ORIGINAL records derive all physical name/heap invariants for
complete actual Apply19/PRINT28 BOTH markers, ANY finite original successful
head and actual dotted tail atomic name-prefix output/event failure.
BOTH head and fault stores retain FULL raw records, exact headCost+3 counters,
earlier I/O and frames with every object/list/Apply/decoder continuation pending.
No head IH, child failure, future run or successor raw state; initial original
source/raw/fuel/separate capacities/no mutations and other failures explicit. -/
theorem raw_apply_print_original_head_dotted_host_limit_failure (env : EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (st : AssemblyLisp.EvalState) (names : SourceNames)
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
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds st names (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) pending hits s1 m dynamic ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      RawRecordEvaluationState env bounds st names (fuel-(headCost+3)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+2)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩ fault := by
  have member:=record_spelling_member spelling
  rw [state.records] at member
  obtain ⟨_,nonzero,_⟩:=InternDynamicStored.nameMember state.nameMemory.dynamicNames offset (printed++byte::tailName) member
  have prefixNonzero : ∀ ch∈printed++[byte],ch≠0 := by
    intro ch hc
    have fullMember : ch∈printed++byte::tailName := by
      rcases List.mem_append.mp hc with hp | eq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp eq))))
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp fullMember
    rw [←eq];exact nonzero i hi
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    apply_print_original_head_dotted_host_limit_failure env printer b bindings st names.spelling m state.memory state.printMemory
      arguments environment index head offset argumentTail middle headRequests headCost found different argumentFound headSource
      printed byte tailName event spelling prefixNonzero fuel names.finish steps (BitVec.ofNat 32 st.cache.toNat)
      pending (BitVec.ofNat 32 bounds.scratch) hits s caller w state.runtime instanceEq enough noMutations
      markerOutput markerEvents outputRoom eventRoom full
  refine ⟨s1,w1,?_,effects,frame,?_,faultFrame,failed⟩
  · exact ⟨state.runtime.afterPrint bindings headState frame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩
  · exact ⟨state.runtime.afterPrint bindings faultState faultFrame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩

/-- Current ORIGINAL records derive all physical name/heap invariants for
complete actual Apply19/PRINT28 BOTH markers, ANY finite original successful
head and actual cons tail atomic name-prefix output/event failure.
BOTH head and fault stores retain FULL raw records, exact headCost+3 counters,
earlier I/O and frames with every object/list/Apply/decoder continuation pending.
No head IH, child failure, future run or successor raw state; initial original
source/raw/fuel/separate capacities/no mutations and other failures explicit. -/
theorem raw_apply_print_original_head_cons_host_limit_failure (env : EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (arguments environment : Ptr)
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
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds st names (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) pending hits s1 m dynamic ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      RawRecordEvaluationState env bounds st names (fuel-(headCost+3)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+3)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩ fault := by
  have member:=record_spelling_member spelling
  rw [state.records] at member
  obtain ⟨_,nonzero,_⟩:=InternDynamicStored.nameMember state.nameMemory.dynamicNames offset (printed++byte::tailName) member
  have prefixNonzero : ∀ ch∈printed++[byte],ch≠0 := by
    intro ch hc
    have fullMember : ch∈printed++byte::tailName := by
      rcases List.mem_append.mp hc with hp | eq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp eq))))
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp fullMember
    rw [←eq];exact nonzero i hi
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    apply_print_original_head_cons_host_limit_failure env printer b bindings st names.spelling m state.memory state.printMemory
      arguments environment index tailIndex head tail offset argumentTail middle headRequests headCost found tailFound argumentFound headSource
      printed byte tailName event spelling prefixNonzero fuel names.finish steps (BitVec.ofNat 32 st.cache.toNat)
      pending (BitVec.ofNat 32 bounds.scratch) hits s caller w state.runtime instanceEq enough noMutations
      markerOutput markerEvents outputRoom eventRoom full
  refine ⟨s1,w1,?_,effects,frame,?_,faultFrame,failed⟩
  · exact ⟨state.runtime.afterPrint bindings headState frame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩
  · exact ⟨state.runtime.afterPrint bindings faultState faultFrame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_print_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_print_original_head_cons_host_limit_failure
