import SectorLispWasm.ListDottedHostFailure
import SectorLispWasm.ListRecursiveHostFailure

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual cell-tail hit36/argument loads enter complete native35 with space32,
atomic head object34 and arbitrary successful name33 prefixes before the next
host fault. ANY child list tail and return remain suspended; no future run/fault. -/
theorem list_cons_atom_head_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (s : StoreRecord) (f : Frame) (fuel : Nat) (steps : I32) (index offset : Nat) (tail : Ptr)
    (middle : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (found : semantic.data.heap index=some (.atom offset,tail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : f.inst=env.inst)
    (savedTail : f.locs[4]?=some (.int32 (runtimeWord (.cell index))))
    (savedMiddle : f.locs[5]?=some (.int32 (registerWord middle)))
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (enough : printed.length+3≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,f,toEList listConsBranch,w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed) byte) := by
  obtain ⟨_,hit⟩:=browser_hit_call b s f w env.hitAddress 36
    (by rw [instanceEq];exact env.hitBinding) (by rw [state.funcs];exact env.hitClosure)
  have hitRest:=browser_run_append hit (toEList [.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_])
  obtain ⟨_,args,_⟩:=browser_run_of_reduceTrans
    (list_cons_arguments s f (runtimeWord (.cell index)) (registerWord middle) savedTail savedMiddle) b (hitWorld w 36)
  have allocated:=memory.allocated index (.atom offset) tail found
  have atom : offset+printed.length<32768 := by
    have bound:=memory.nameBound offset (printed++byte::tailName) spelling
    simp only [List.length_append,List.length_cons] at bound;omega
  have capacity : offset+printed.length+1≤lengthMem m := by
    have bound:=memory.nameCapacity offset (printed++byte::tailName) spelling
    simp only [List.length_append,List.length_cons] at bound;omega
  have child:=list_native_atom_head_host_limit_failure env b s f m semantic.data.heap index semantic.data.next fuel steps offset tail
    32 middle printed byte tailName (hitWorld w 36) event state instanceEq memory.heap found allocated
    (memory.encoded index allocated) (memory.addressFits index allocated) (memory.cellCapacity index allocated)
    (memory.nameStored _ _ spelling) nonzero atom capacity enough noMutations
    (by simpa only [hitWorld,show (AssemblyPrinter.characterRequests browserPrintContext (32 : X86.Byte)).length=1 by decide] using outputRoom)
    (by simpa only [hitWorld,show (AssemblyPrinter.characterRequests browserPrintContext (32 : X86.Byte)).length=1 by decide] using eventRoom) full
  have expanded:=child.append [.basic .return_]
  have path:=expanded.before (browser_run_trans hitRest args)
  simpa only [listConsBranch,listPrintCode,toEList,List.map_cons,List.map_nil,const32,appendBrowserConfig,
    List.cons_append,List.nil_append,show extendedByte (32 : X86.Byte)=(32 : I32) by decide] using path

/-- Real cell-tail selection and every block/label/native caller remain pending
when the complete recursive list35 atomic head reaches its actual host fault. -/
theorem list_cons_suffix_atom_head_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (s : StoreRecord) (caller f : Frame) (fuel : Nat) (steps : I32) (index offset : Nat) (tail : Ptr)
    (middle : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (found : semantic.data.heap index=some (.atom offset,tail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : f.inst=env.inst)
    (savedTail : f.locs[4]?=some (.int32 (runtimeWord (.cell index))))
    (savedMiddle : f.locs[5]?=some (.int32 (registerWord middle)))
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (enough : printed.length+3≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,[.local 1 f [.label 1 [] listPrintSuffix]],w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w 36) (extendedByte 32)) 34) printed) byte) := by
  let rest:=toEList (listNilCheck++listDotted)
  have allocated:=memory.allocated index (.atom offset) tail found
  have cell : 32768≤(runtimeWord (.cell index)).toNat := by
    change 32768≤(BitVec.ofNat 32 (32768+4*index)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (memory.encoded index allocated)];omega
  have selected:=reduceTrans_append (list_cons_check s f (runtimeWord (.cell index)) savedTail cell) rest
  obtain ⟨_,preRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_native_context selected caller 1) b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) listConsBranch)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList listConsBranch)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have body:=list_cons_atom_head_host_limit_failure env b semantic names m memory s f fuel steps index offset tail middle w found
    printed byte tailName event state instanceEq savedTail savedMiddle spelling nonzero enough noMutations outputRoom eventRoom full
  have wrapped:=((((body.label 0 []).append rest).label 1 []).native caller 1)
  simpa only [listPrintSuffix,toEList,List.map_append,List.append_assoc,rest] using
    wrapped.before (BrowserRun.tail preRun (.internal enter))

/-- Whole native35 constructs an arbitrary finite ORIGINAL successful head,
then selects its cell tail, hit36, nested native35 space marker and atomic head
name-prefix host fault. Exact successful head/fault states, I/O, frames, both
list callers and every further tail survive. No head IH/future failure/run.
Initial source/memory/fuel/host capacities/no mutations and other failures explicit. -/
theorem list_native_original_head_cons_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (marker : X86.Byte) (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.cell tailIndex))
    (tailFound : semantic.data.heap tailIndex=some (.atom offset,tail))
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter registers marker) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : caller.inst=env.inst)
    (enough : headCost+1+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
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
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext marker++headRequests) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore env.toPrintRuntime s1 (fuel-(headCost+1)) (steps+BitVec.ofNat 32 (headCost+1)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      ListRuntimeState env semantic.data.next (fuel-(headCost+1)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+1)+BitVec.ofNat 32 (printed.length+3)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,listPrintCode index marker registers,w⟩ fault := by
  have headSim:=print_object_cost_simulation env b semantic names m memory head
    (AssemblyPrinter.putCharacter registers marker) middle headRequests headSource
  obtain ⟨_,s1,w1,preRun,state1,effects,frame⟩:=print_head_phase env b semantic names m memory index head (.cell tailIndex)
    marker registers middle headRequests headCost 0 fuel steps s caller w found headSim state instanceEq (by omega) noMutations
    (by split at outputRoom <;> omega) (by omega)
  have output : w1.output.length=w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length := by
    rw [effects.output_length,List.length_append];omega
  have events : w1.events.length=w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length := by
    rw [effects.events_length,List.length_append];omega
  have full1 : if event then 524288≤(nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed).output.length := by
    have markerLength : (characterBytes (extendedByte 32)).length=1 := by decide
    cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
    · rw [(PrintEffects.name _ _).output_length]
      simpa only [characterWorld,hitWorld,List.length_append,markerLength,output] using full
    · rw [(PrintEffects.name _ _).events_length]
      simpa only [characterWorld,hitWorld,List.length_append,List.length_map,markerLength,events] using full
  have failed:=list_cons_suffix_atom_head_host_limit_failure env b semantic names m memory s1 caller
    (listPrintAfterHead env index marker registers middle head (.cell tailIndex)) (fuel-(headCost+1))
    (steps+BitVec.ofNat 32 (headCost+1)) tailIndex offset tail middle w1 tailFound printed byte tailName event state1 rfl
    (list_print_saved_tail _ _ _ _ _ _ _) (list_print_saved_middle _ _ _ _ _ _ _) spelling nonzero (by omega)
    (effects.mutations.trans noMutations) (by rw [output];exact outputRoom) (by rw [events];exact eventRoom) full1
  have finalState:=list_print_prefix_state env s1 m semantic.data.next (fuel-(headCost+1)) (printed.length+3)
    (steps+BitVec.ofNat 32 (headCost+1)) (by omega) state1
  have finalFrame:=frame.trans (print_prefix_frame env.toPrintRuntime s1 (fuel-(headCost+1)) (printed.length+3)
    (steps+BitVec.ofNat 32 (headCost+1)))
  refine ⟨s1,w1,state1,effects,frame,?_,?_,failed.before preRun⟩
  · cases event <;> exact finalState
  · cases event <;> exact finalFrame

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_cons_atom_head_host_limit_failure
#print axioms SectorLisp.WasmBridge.list_cons_suffix_atom_head_host_limit_failure
#print axioms SectorLisp.WasmBridge.list_native_original_head_cons_host_limit_failure
