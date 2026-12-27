import SectorLispWasm.RepairedPrintFaultState
import SectorLispWasm.ListDottedComposition

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual dotted hit37/marker249/object34/name33 prefix reaches a concrete
host capacity fault. The closing41/put32 and native returns remain suspended;
no child failure or future run is supplied. Initial state/name/fuel/capacities
and no mutations are explicit. This begins after the earlier list head. -/
theorem list_dotted_atom_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (f : Frame) (m : Memory) (count fuel : Nat) (steps : I32)
    (offset : Nat) (middle : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : f.inst=env.inst)
    (savedTail : f.locs[4]?=some (.int32 (BitVec.ofNat 32 offset)))
    (savedMiddle : f.locs[5]?=some (.int32 (registerWord middle)))
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+2≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,f,toEList listDotted,w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed) byte) := by
  obtain ⟨_,hit⟩:=browser_hit_call b s f w env.hitAddress 37
    (by rw [instanceEq];exact env.hitBinding) (by rw [state.funcs];exact env.hitClosure)
  have hitRest:=browser_run_append hit
    (toEList [.getLocal 4,.getLocal 5,.const (.int32 249),.call 32,.call 34,.const (.int32 41),.call 32])
  obtain ⟨_,args,_⟩:=browser_run_of_reduceTrans
    (list_dotted_arguments s f (BitVec.ofNat 32 offset) (registerWord middle) savedTail savedMiddle) b (hitWorld w 37)
  have markerLength : (characterBytes (extendedByte 249)).length=1 := by decide
  obtain ⟨putActs,put⟩:=put_correct env.toPutRuntime b s f (hitWorld w 37) (registerWord middle) (extendedByte 249)
    instanceEq state.funcs noMutations
    (by simp only [hitWorld,markerLength];split at outputRoom <;> omega)
    (by simp only [hitWorld,markerLength];omega)
  rw [put_registers_refine] at put
  have expanded:=browser_run_append (browser_run_values put [.int32 (BitVec.ofNat 32 offset)])
    [.basic (.call 34),const32 41,.basic (.call 32)]
  have expanded' : BrowserRun b putActs
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),const32 (registerWord middle),const32 249,.basic (.call 32),
        .basic (.call 34),const32 41,.basic (.call 32)],hitWorld w 37⟩
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),const32 (registerWord (AssemblyPrinter.putCharacter middle 249)),
        .basic (.call 34),const32 41,.basic (.call 32)],characterWorld (hitWorld w 37) (extendedByte 249)⟩ := by
    simpa only [valuesBrowserConfig,appendBrowserConfig,vToEList,const32,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,extendedByte,BitVec.ofNat_eq_ofNat,BitVec.toNat_ofNat,Nat.reduceMod] using expanded
  have tailOutput : (characterWorld (hitWorld w 37) (extendedByte 249)).output.length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144 := by
    simpa only [characterWorld,hitWorld,List.length_append,markerLength] using outputRoom
  have tailEvents : (characterWorld (hitWorld w 37) (extendedByte 249)).events.length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288 := by
    simpa only [characterWorld,hitWorld,List.length_append,List.length_map,markerLength] using eventRoom
  have child:=object_atom_recursive_host_limit_failure env.toObjectRuntime b s f m fuel steps offset
    (AssemblyPrinter.putCharacter middle 249) printed byte tailName (characterWorld (hitWorld w 37) (extendedByte 249)) event
    state.toPrintRuntimeState instanceEq stored nonzero atom capacity enough noMutations tailOutput tailEvents full
  have path:=((child.append [const32 41,.basic (.call 32)]).before expanded').before (browser_run_trans hitRest args)
  simpa only [listDotted,toEList,List.map_cons,List.map_nil,const32,appendBrowserConfig,List.cons_append,List.nil_append] using path

/-- Actual non-cell/non-NIL selection precedes the dotted tail fault; both
list/native contexts are retained without a synthetic normal return. -/
theorem list_dotted_suffix_atom_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (caller f : Frame) (m : Memory) (count fuel : Nat) (steps : I32)
    (offset : Nat) (middle : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : f.inst=env.inst)
    (savedTail : f.locs[4]?=some (.int32 (BitVec.ofNat 32 offset)))
    (savedMiddle : f.locs[5]?=some (.int32 (registerWord middle))) (different : offset≠0)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+2≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,[.local 1 f [.label 1 [] listPrintSuffix]],w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w 37) (extendedByte 249)) 34) printed) byte) := by
  have address : (BitVec.ofNat 32 offset).toNat=offset := Nat.mod_eq_of_lt (by omega)
  have nonzeroWord : BitVec.ofNat 32 offset≠BitVec.ofNat 32 0 := by
    intro zero;have eq:=congrArg BitVec.toNat zero;rw [address] at eq;exact different eq
  have cons:=reduceTrans_append (list_cons_false s f (BitVec.ofNat 32 offset) savedTail (by rw [address];omega))
    (toEList (listNilCheck++listDotted))
  have nilPath:=reduceTrans_append (list_nil_false s f (BitVec.ofNat 32 offset) savedTail nonzeroWord) (toEList listDotted)
  have selected : ReduceTrans (s,f,listPrintSuffix) (s,f,toEList listDotted) := by
    simpa only [ReduceTrans,ReduceTuple,listPrintSuffix,toEList,List.map_append,List.nil_append,List.append_assoc] using cons.trans nilPath
  obtain ⟨_,preRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_native_context selected caller 1) b w
  have body:=list_dotted_atom_host_limit_failure env b s f m count fuel steps offset middle w printed byte tailName event
    state instanceEq savedTail savedMiddle stored nonzero atom capacity enough noMutations outputRoom eventRoom full
  exact ((body.label 1 []).native caller 1).before preRun

/-- Complete native35 executes its tick/fields/marker and ANY finite ORIGINAL
successful head, then its actual dotted atomic tail/name-prefix output/event
fault. The successful head is source-generated, not an IH or future run. Exact
head/fault state, earlier I/O, store frame and every unexecuted close41/native
caller survive. Separate output/event capacities count only successful prefixes;
initial source/name/memory/fuel/no-mutation duties and other failures stay explicit. -/
theorem list_native_original_head_dotted_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : PrintMemory semantic names m) (index : Nat) (head : Ptr) (offset : Nat)
    (marker : X86.Byte) (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter registers marker) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : caller.inst=env.inst)
    (enough : headCost+1+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState env semantic.data.next (fuel-(headCost+1)) (steps+BitVec.ofNat 32 (headCost+1)) s1 m ∧
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext marker++headRequests) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore env.toPrintRuntime s1 (fuel-(headCost+1)) (steps+BitVec.ofNat 32 (headCost+1)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      ListRuntimeState env semantic.data.next (fuel-(headCost+1)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+1)+BitVec.ofNat 32 (printed.length+2)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,listPrintCode index marker registers,w⟩ fault := by
  have headSim:=print_object_cost_simulation env b semantic names m memory head
    (AssemblyPrinter.putCharacter registers marker) middle headRequests headSource
  obtain ⟨_,s1,w1,preRun,state1,effects,frame⟩:=print_head_phase env b semantic names m memory index head (.atom offset)
    marker registers middle headRequests headCost 0 fuel steps s caller w found headSim state instanceEq (by omega) noMutations
    (by split at outputRoom <;> omega) (by omega)
  have output : w1.output.length=w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length := by
    rw [effects.output_length,List.length_append];omega
  have events : w1.events.length=w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length := by
    rw [effects.events_length,List.length_append];omega
  have noMutations1 : w1.mutations=[] := effects.mutations.trans noMutations
  have markerLength : (characterBytes (extendedByte 249)).length=1 := by decide
  have full1 : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed).output.length := by
    cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
    · rw [(PrintEffects.name _ _).output_length]
      simpa only [characterWorld,hitWorld,List.length_append,markerLength,output] using full
    · rw [(PrintEffects.name _ _).events_length]
      simpa only [characterWorld,hitWorld,List.length_append,List.length_map,markerLength,events] using full
  have atom : offset+printed.length<32768 := by
    have bound:=memory.nameBound offset (printed++byte::tailName) spelling
    simp only [List.length_append,List.length_cons] at bound;omega
  have capacity : offset+printed.length+1≤lengthMem m := by
    have bound:=memory.nameCapacity offset (printed++byte::tailName) spelling
    simp only [List.length_append,List.length_cons] at bound;omega
  have failed:=list_dotted_suffix_atom_host_limit_failure env b s1 caller
    (listPrintAfterHead env index marker registers middle head (.atom offset)) m semantic.data.next
    (fuel-(headCost+1)) (steps+BitVec.ofNat 32 (headCost+1)) offset middle w1 printed byte tailName event
    state1 rfl (list_print_saved_tail _ _ _ _ _ _ _) (list_print_saved_middle _ _ _ _ _ _ _) different
    (memory.nameStored _ _ spelling) nonzero atom capacity (by omega) noMutations1
    (by rw [output];exact outputRoom) (by rw [events];exact eventRoom) full1
  have finalState:=list_print_prefix_state env s1 m semantic.data.next (fuel-(headCost+1)) (printed.length+2)
    (steps+BitVec.ofNat 32 (headCost+1)) (by omega) state1
  have finalFrame:=frame.trans (print_prefix_frame env.toPrintRuntime s1 (fuel-(headCost+1)) (printed.length+2)
    (steps+BitVec.ofNat 32 (headCost+1)))
  refine ⟨s1,w1,state1,effects,frame,?_,?_,failed.before preRun⟩
  · cases event <;> exact finalState
  · cases event <;> exact finalFrame

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_dotted_atom_host_limit_failure
#print axioms SectorLisp.WasmBridge.list_dotted_suffix_atom_host_limit_failure
#print axioms SectorLisp.WasmBridge.list_native_original_head_dotted_host_limit_failure
