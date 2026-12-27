import SectorLispWasm.ListConsHostFailure
import SectorLispWasm.ObjectCellHostFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Actual object34 cell entry, tick and unsigned tag/argument path reach its
native35 call. The prefix has no host effect and assumes no child execution. -/
theorem object_cell_list_host_prefix (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (caller : Frame) (m : Memory) (count fuel index : Nat) (steps : I32)
    (registers : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : caller.inst=env.inst)
    (positive : 0<fuel) (cell : 32768≤(runtimeWord (.cell index)).toNat) :
    ∃ acts, BrowserRun b acts ⟨s,caller,objectPrintCode (.cell index) registers,w⟩
      ⟨printTickStore env.toPrintRuntime s fuel steps,caller,
        [.local 1 {inst:=env.inst,locs:=[.int32 (runtimeWord (.cell index)),.int32 (registerWord registers)]}
          [.label 1 [] (listPrintCode index 40 registers)]],w⟩ := by
  let p := runtimeWord (.cell index)
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (registerWord registers)]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have savedP : entry.locs[0]?=some (.int32 p) := by simp [entry]
  have savedRegisters : entry.locs[1]?=some (.int32 (registerWord registers)) := by simp [entry]
  have call : ReduceTuple (s,caller,[const32 p,const32 (registerWord registers),.basic (.call 34)])
      (s,caller,[const32 p,const32 (registerWord registers),.invoke env.objectAddress]) := by
    simpa only [ReduceTuple,const32,List.append_nil,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call (by rw [instanceEq];exact env.objectBinding))
        [const32 p,const32 (registerWord registers)] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 p,const32 (registerWord registers),.invoke env.objectAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [] PrintBody.object)
      [.i32,.i32] [] [.int32 p,.int32 (registerWord registers)] 2 0 [] env.inst
      (by rw [state.funcs];exact env.objectClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨tick,_⟩ := state.toPrintRuntimeState.tickExecution positive entry rfl
  have check := object_cell_check s1 entry p savedP cell
  have args := object_list_arguments s1 entry p (registerWord registers) savedP savedRegisters
  have tickRest := reduceTrans_append tick (toEList (objectCheck++objectListArgs))
  have checkRest := reduceTrans_append check (toEList objectListArgs)
  have path : ReduceTrans (s,entry,toEList PrintBody.object)
      (s1,entry,[const32 p,const32 40,const32 (registerWord registers),.basic (.call 35)]) := by
    simpa only [ReduceTrans,ReduceTuple,object_body_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.nil_append,s1] using (tickRest.trans checkRest).trans args
  have entered := (.tail (.tail .refl call) invoke : ReduceTrans
    (s,caller,[const32 p,const32 (registerWord registers),.basic (.call 34)])
    (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]))
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context path caller 1)) b w
  refine ⟨preActs,?_⟩
  simpa only [objectPrintCode,listPrintCode,p,s1,
    show extendedByte (40 : X86.Byte)=(40 : I32) by decide] using pre

/-- Full actual object34 cell call constructs an arbitrary finite ORIGINAL
successful list head, then the actual dotted tail name-prefix host failure.
Both object/list callers and every unexecuted continuation remain pending.
Exact head/fault states, wrapping counters, earlier I/O and frames survive;
no head IH, child failure, future run or successor state. Initial source,
memory, fuel, separate host capacities/no mutations and other failures explicit. -/
theorem object_cell_original_head_dotted_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : PrintMemory semantic names m) (index : Nat) (head : Ptr) (offset : Nat)
    (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter registers 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : caller.inst=env.inst)
    (enough : headCost+2+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState env semantic.data.next (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) s1 m ∧
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore env.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      ListRuntimeState env semantic.data.next (fuel-(headCost+2)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+2)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,objectPrintCode (.cell index) registers,w⟩ fault := by
  have allocated:=memory.allocated index head (.atom offset) found
  have cell : 32768≤(runtimeWord (.cell index)).toNat := by
    change 32768≤(BitVec.ofNat 32 (32768+4*index)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (memory.encoded index allocated)];omega
  obtain ⟨_,preRun⟩:=object_cell_list_host_prefix env b s caller m semantic.data.next fuel index steps registers w
    state instanceEq (by omega) cell
  let ticked:=printTickStore env.toPrintRuntime s fuel steps
  let entry : Frame:={inst:=env.inst,locs:=[.int32 (runtimeWord (.cell index)),.int32 (registerWord registers)]}
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    list_native_original_head_dotted_host_limit_failure env b semantic names m memory
      index head offset 40 registers middle headRequests headCost found different headSource printed byte tailName event spelling nonzero
      (fuel-1) (steps+1) ticked entry w (state.afterTick (by omega)) rfl
      (by omega) noMutations outputRoom eventRoom full
  have fuelEq : fuel-1-(headCost+1)=fuel-(headCost+2) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (headCost+1)=steps+BitVec.ofNat 32 (headCost+2) :=
    name_steps_add steps (headCost+1)
  rw [fuelEq,stepsEq] at headState faultState faultFrame failed
  have headFrame:=(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans frame
  have finalFrame:=(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans faultFrame
  have wrapped:=((failed.label 1 []).native caller 1).before preRun
  exact ⟨s1,w1,headState,effects,headFrame,faultState,finalFrame,wrapped⟩

/-- Full actual object34 cell call constructs an arbitrary finite ORIGINAL
successful list head, then the actual cons tail name-prefix host failure.
Both object/list callers and every unexecuted continuation remain pending.
Exact head/fault states, wrapping counters, earlier I/O and frames survive;
no head IH, child failure, future run or successor state. Initial source,
memory, fuel, separate host capacities/no mutations and other failures explicit. -/
theorem object_cell_original_head_cons_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.cell tailIndex))
    (tailFound : semantic.data.heap tailIndex=some (.atom offset,tail))
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter registers 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : caller.inst=env.inst)
    (enough : headCost+2+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState env semantic.data.next (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) s1 m ∧
      PrintEffects w w1 (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore env.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      ListRuntimeState env semantic.data.next (fuel-(headCost+2)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+3)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,objectPrintCode (.cell index) registers,w⟩ fault := by
  have allocated:=memory.allocated index head (.cell tailIndex) found
  have cell : 32768≤(runtimeWord (.cell index)).toNat := by
    change 32768≤(BitVec.ofNat 32 (32768+4*index)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (memory.encoded index allocated)];omega
  obtain ⟨_,preRun⟩:=object_cell_list_host_prefix env b s caller m semantic.data.next fuel index steps registers w
    state instanceEq (by omega) cell
  let ticked:=printTickStore env.toPrintRuntime s fuel steps
  let entry : Frame:={inst:=env.inst,locs:=[.int32 (runtimeWord (.cell index)),.int32 (registerWord registers)]}
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    list_native_original_head_cons_host_limit_failure env b semantic names m memory
      index tailIndex head tail offset 40 registers middle headRequests headCost found tailFound headSource printed byte tailName event spelling nonzero
      (fuel-1) (steps+1) ticked entry w (state.afterTick (by omega)) rfl
      (by omega) noMutations outputRoom eventRoom full
  have fuelEq : fuel-1-(headCost+1)=fuel-(headCost+2) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (headCost+1)=steps+BitVec.ofNat 32 (headCost+2) :=
    name_steps_add steps (headCost+1)
  rw [fuelEq,stepsEq] at headState faultState faultFrame failed
  have headFrame:=(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans frame
  have finalFrame:=(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans faultFrame
  have wrapped:=((failed.label 1 []).native caller 1).before preRun
  exact ⟨s1,w1,headState,effects,headFrame,faultState,finalFrame,wrapped⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_cell_list_host_prefix
#print axioms SectorLisp.WasmBridge.object_cell_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.object_cell_original_head_cons_host_limit_failure
