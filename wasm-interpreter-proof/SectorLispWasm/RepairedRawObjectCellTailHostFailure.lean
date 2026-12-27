import SectorLispWasm.ObjectCellTailHostFailure

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Current ORIGINAL raw records supply every name/heap physical invariant for
complete object34 cell/native35: any finite original successful head then a concrete dotted
tail output/event failure. Both head and fault stores retain the FULL raw-record
state, exact counters and ordered earlier I/O; closing/native contexts stay
pending. No supplied head IH, future failed run or successor raw state. Initial
source/liveness/fuel/host-capacity/no-mutation duties and other failures remain. -/
theorem raw_object_cell_original_head_dotted_host_limit_failure
    (env : EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (bindings : EvaluatorPrintBindings env printer) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (index : Nat) (head : Ptr) (offset : Nat)
    (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : st.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (headSource : PrintObjectCost browserPrintContext st names.spelling head
      (AssemblyPrinter.putCharacter registers 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names.spelling offset=some (printed++byte::tailName))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : headCost+2+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds st names (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2))
        pending hits s1 m dynamic ∧
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      RawRecordEvaluationState env bounds st names (fuel-(headCost+2)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+2)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,objectPrintCode (.cell index) registers,w⟩ fault := by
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
    object_cell_original_head_dotted_host_limit_failure printer b st names.spelling m state.printMemory index head offset
      registers middle headRequests headCost found different headSource printed byte tailName event spelling
      prefixNonzero fuel steps s caller w (state.runtime.toPrinter bindings) (instanceEq.trans bindings.instEq.symm)
      enough noMutations outputRoom eventRoom full
  refine ⟨s1,w1,?_,effects,frame,?_,faultFrame,failed⟩
  · exact ⟨state.runtime.afterPrint bindings headState frame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩
  · exact ⟨state.runtime.afterPrint bindings faultState faultFrame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩


/-- Current ORIGINAL raw records supply every name/heap physical invariant for
complete object34 cell/native35: any finite original successful head then a concrete cell
tail/nested atomic head output/event failure. Both head and fault stores retain the FULL raw-record
state, exact counters and ordered earlier I/O; both list/native contexts stay
pending. No supplied head IH, future failed run or successor raw state. Initial
source/liveness/fuel/host-capacity/no-mutation duties and other failures remain. -/
theorem raw_object_cell_original_head_cons_host_limit_failure
    (env : EvaluatorRuntime) (bounds : ScanBounds) (printer : ListRuntime)
    (bindings : EvaluatorPrintBindings env printer) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : st.data.heap index=some (head,.cell tailIndex))
    (tailFound : st.data.heap tailIndex=some (.atom offset,tail))
    (headSource : PrintObjectCost browserPrintContext st names.spelling head
      (AssemblyPrinter.putCharacter registers 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names.spelling offset=some (printed++byte::tailName))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : headCost+2+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      RawRecordEvaluationState env bounds st names (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2))
        pending hits s1 m dynamic ∧
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      RawRecordEvaluationState env bounds st names (fuel-(headCost+2)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+3)) pending hits fault.store m dynamic ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,objectPrintCode (.cell index) registers,w⟩ fault := by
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
    object_cell_original_head_cons_host_limit_failure printer b st names.spelling m state.printMemory index tailIndex head tail offset
      registers middle headRequests headCost found tailFound headSource printed byte tailName event spelling
      prefixNonzero fuel steps s caller w (state.runtime.toPrinter bindings) (instanceEq.trans bindings.instEq.symm)
      enough noMutations outputRoom eventRoom full
  refine ⟨s1,w1,?_,effects,frame,?_,faultFrame,failed⟩
  · exact ⟨state.runtime.afterPrint bindings headState frame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩
  · exact ⟨state.runtime.afterPrint bindings faultState faultFrame,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩


end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_object_cell_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_object_cell_original_head_cons_host_limit_failure
