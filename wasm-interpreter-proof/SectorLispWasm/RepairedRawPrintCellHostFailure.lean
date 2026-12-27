import SectorLispWasm.RepairedApplyPrintCellHostFailure
import SectorLispWasm.RepairedRawPrint

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Current ORIGINAL source records derive the stored non-NUL name and its
memory/atom capacities. Complete actual Apply19/PRINT28 executes BOTH marker
cases, arbitrary successful name prefixes and the next output/event exception.
All raw entry state, earlier I/O/ticks and suspended caller contexts are retained;
no name-memory oracle, child failure, future run or normal return is supplied.
Initial raw representation/fuel/host-capacities/no mutations remain explicit.
The first value is a cell with an atomic head and ANY tail; cell/list/native
contexts also remain pending. Initialized reachability, other mutation/GC/failures and whole Goal remain open. -/
theorem raw_apply_print_cell_host_limit_failure (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (arguments environment : Ptr) (index offset : Nat) (cellTail tail : Ptr)
    (cellFound : st.data.heap index=some (.atom offset,cellTail))
    (found : AssemblyLisp.fetch st arguments=some (.cell index,tail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : printed.length+5≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
      (nameHostFault event (printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s fuel steps)
          (fuel-1) (steps+1) (printed.length+4))
        (nameWorld (hitWorld (characterWorld (printMarkerWorld (hitWorld w 17) arguments) (extendedByte 40)) 34) printed) byte) := by
  have member:=record_spelling_member spelling
  rw [state.records] at member
  obtain ⟨stored,nonzero,atom⟩:=InternDynamicStored.nameMember state.nameMemory.dynamicNames offset (printed++byte::tailName) member
  have prefixNonzero : ∀ ch∈printed++[byte],ch≠0 := by
    intro ch hc
    have fullMember : ch∈printed++byte::tailName := by
      rcases List.mem_append.mp hc with hp | eq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp eq))))
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp fullMember
    rw [←eq]
    exact nonzero i hi
  have prefixAtom : offset+printed.length<32768 := by
    simp only [List.length_append,List.length_cons] at atom;omega
  have capacity : offset+printed.length+1≤lengthMem m := by
    have room:=state.nameMemory.atomMemory
    simp only [List.length_append,List.length_cons] at atom;omega
  exact apply_print_cell_host_limit_failure env printer b bindings st m state.memory arguments environment index offset cellTail tail cellFound found
    printed byte tailName event fuel names.finish steps (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch)
    hits s caller w state.runtime instanceEq stored prefixNonzero prefixAtom capacity enough noMutations
    markerOutput markerEvents outputRoom eventRoom full

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_print_cell_host_limit_failure
