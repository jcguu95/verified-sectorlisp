import SectorLispWasm.ListNativeFuelFailure
import SectorLispWasm.ObjectCellComposition

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Complete object34 cell execution reaches fuel exhaustion in the actual
    list35/atomic-head/name33 calls. The initial heap, stored name and capacities
    suffice: no child execution or future state is assumed. Both outer ticks,
    marker output and name prefix survive the suspended caller contexts.
    Work aided by Muse Spark and Codex. -/
theorem object_cell_atom_head_fuel_failure (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (caller : Frame) (m : Memory) (heap : Heap)
    (index count fuel : Nat) (steps : I32) (offset : Nat) (tail : Ptr)
    (registers : AssemblyPrinter.PrintRegisters) (name : List X86.Byte) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : caller.inst=env.inst)
    (positive : 1<fuel) (heapStored : HeapStored heap count (memoryView m.data))
    (found : heap index=some (.atom offset,tail)) (allocated : index<count)
    (bound : 32768+4*index<4294967296) (fits : cellAddress index<4294967296)
    (cellCapacity : cellAddress index+8≤lengthMem m)
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name,byte≠0)
    (atom : offset+name.length<32768) (capacity : offset+name.length+1≤lengthMem m)
    (exhaustion : fuel≤name.length+3)
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b ⟨s,caller,objectPrintCode (.cell index) registers,w⟩
      ⟨printExhaustedStore env.toPrintRuntime s fuel steps,
        nameWorld (if fuel-2=0 then characterWorld w (extendedByte 40)
          else hitWorld (characterWorld w (extendedByte 40)) 34) (name.take (fuel-3)),.abort 1 0⟩ := by
  let p := runtimeWord (.cell index)
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (registerWord registers)]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have cell : 32768≤p.toNat := by
    change 32768≤(BitVec.ofNat 32 (32768+4*index)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    omega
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
  obtain ⟨tick,_⟩ := state.toPrintRuntimeState.tickExecution (by omega) entry rfl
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
  have state1 : ListRuntimeState env count (fuel-1) (steps+1) s1 m := state.afterTick (by omega)
  have child := list_native_atom_head_fuel_failure env b s1 entry m heap index count (fuel-1)
    (steps+1) offset tail 40 registers name w state1 rfl (by omega) heapStored found allocated
    bound fits cellCapacity stored nonzero atom capacity (by omega) abortAddress abortBinding
    abortClosure noMutations outputRoom eventRoom
  have wrapped := ((child.label 1 []).native caller 1)
  have wrapped' : BrowserFailedExecution b
      ⟨s1,caller,[.local 1 entry [.label 1 []
        [const32 p,const32 40,const32 (registerWord registers),.basic (.call 35)]]],w⟩
      ⟨printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1),
        nameWorld (if fuel-1-1=0 then characterWorld w (extendedByte 40)
          else hitWorld (characterWorld w (extendedByte 40)) 34) (name.take (fuel-1-2)),.abort 1 0⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,listPrintCode,p,
      show extendedByte (40 : X86.Byte)=(40 : I32) by decide] using wrapped
  have exhausted : printExhaustedStore env.toPrintRuntime s fuel steps =
      printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1) := by
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  simpa only [objectPrintCode,p,exhausted,Nat.sub_sub,show 1+1=2 by rfl,
    show 1+2=3 by rfl] using wrapped'.before pre

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_cell_atom_head_fuel_failure
