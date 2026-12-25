import SectorLispWasm.NameFuelFailure
import SectorLispWasm.ObjectAtom

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Complete native object34 at fuel0 aborts before atom/list selection.
Actual caller, memory and host world are preserved; no pointer hypothesis is needed. -/
theorem object_zero_fuel_failure (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (steps p registers : I32) (w : HostWorld)
    (abortAddress : Nat) (state : PrintRuntimeState env.toPrintRuntime 0 steps s m)
    (instanceEq : caller.inst=env.inst) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    BrowserFailedExecution b ⟨s,caller,[const32 p,const32 registers,.basic (.call 34)],w⟩
      ⟨s,w,.abort 1 0⟩ := by
  let entry : Frame := ⟨[.int32 p,.int32 registers],env.inst⟩
  let fuelGlobal : Global := {env.fuelTemplate with val := .int32 0}
  have lookup : s.globals[3]?=some fuelGlobal := by
    simpa only [fuelGlobal,show BitVec.ofNat 32 0=(0 : I32) by decide +kernel] using state.fuelLookup
  have tickBody := tick_zero_body_abort s ⟨[],env.inst⟩ 3 env.requireAddress abortAddress fuelGlobal
    env.fuelBinding lookup rfl env.requireBinding (by rw [state.funcs];exact env.requireClosure)
    abortBinding (by rw [state.funcs];exact abortClosure)
  have tickCall := call_native_abort_path s entry env.inst 6 env.tickAddress [] [] [] GuardBody.tickBody []
    1 0 env.tickBinding (by rw [state.funcs];exact env.tickClosure) rfl tickBody
  have body : AbortPath s entry (toEList PrintBody.object) 1 0 := by
    simpa only [object_body_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      vToEList,List.nil_append,List.append_assoc] using tickCall.append (toEList (objectCheck++objectListArgs))
  have called := call_native_abort_path s caller env.inst 34 env.objectAddress [.i32,.i32] [.i32] []
    PrintBody.object [.int32 p,.int32 registers] 1 0
    (by rw [instanceEq];exact env.objectBinding) (by rw [state.funcs];exact env.objectClosure) rfl body
  exact called.failed_execution b w

/-- Full native34 atom execution reaches recursive native33 fuel exhaustion
only after its actual tick and hit34. Prefix output/events, all tick-store changes
and the saved return/alternate list branch are retained. No child failure or
future store is supplied; initial finite-name/host capacities are explicit. -/
theorem object_atom_recursive_fuel_failure (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env.toPrintRuntime fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (positive : 0 < fuel) (exhaustion : fuel-1 ≤ name.length)
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨printExhaustedStore env.toPrintRuntime s fuel steps,
        nameWorld (hitWorld w 34) (name.take (fuel-1)),.abort 1 0⟩ := by
  let p := BitVec.ofNat 32 offset
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (registerWord registers)]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  let rest := toEList objectListArgs
  have address : p.toNat = offset := Nat.mod_eq_of_lt (by omega)
  have savedP : entry.locs[0]? = some (.int32 p) := by simp [entry]
  have savedRegisters : entry.locs[1]? = some (.int32 (registerWord registers)) := by simp [entry]
  have call : ReduceTuple (s,caller,[const32 p,const32 (registerWord registers),.basic (.call 34)])
      (s,caller,[const32 p,const32 (registerWord registers),.invoke env.objectAddress]) := by
    simpa only [ReduceTuple,const32,List.append_nil,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call (by rw [instanceEq]; exact env.objectBinding))
        [const32 p,const32 (registerWord registers)] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 p,const32 (registerWord registers),.invoke env.objectAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [] PrintBody.object)
      [.i32,.i32] [] [.int32 p,.int32 (registerWord registers)] 2 0 [] env.inst
      (by rw [state.funcs]; exact env.objectClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨tick,state1⟩ := state.tickExecution positive entry rfl
  have checked := object_atom_check s1 entry p savedP (by rw [address]; omega)
  have tickRest := reduceTrans_append tick (toEList (objectCheck ++ objectListArgs))
  have checkRest := reduceTrans_append checked rest
  have selectedPath : ReduceTrans (s,entry,toEList PrintBody.object)
      (s1,entry,[.basic (.block (.result none) objectAtomBranch)] ++ rest) := by
    simpa only [ReduceTrans,ReduceTuple,object_body_exact,toEList,List.map_append,List.map_cons,List.map_nil,List.nil_append,
      List.append_assoc,s1,rest] using tickRest.trans checkRest
  have initial := (.tail (.tail .refl call) invoke : ReduceTrans
    (s,caller,[const32 p,const32 (registerWord registers),.basic (.call 34)])
    (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]))
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (initial.trans (reduceTrans_native_context selectedPath caller 1)) b w
  have enter : ReduceTuple
      (s1,caller,[.local 1 entry [.label 1 [] ([.basic (.block (.result none) objectAtomBranch)] ++ rest)]])
      (s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] (toEList objectAtomBranch)] ++ rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) rest) 1)
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s1 entry w env.hitAddress 34 env.hitBinding
    (by rw [state1.funcs]; exact env.hitClosure)
  have hitRest := browser_run_append hit (toEList [.getLocal 0,.getLocal 1,.call 33,.return_])
  obtain ⟨argsActs,args,_⟩ := browser_run_of_reduceTrans
    (object_name_arguments s1 entry p (registerWord registers) savedP savedRegisters) b (hitWorld w 34)
  have argsRun := browser_run_trans hitRest args
  have child := name_recursive_fuel_failure env.toPrintRuntime b s1 entry m (fuel-1) (steps+1)
    offset registers name (hitWorld w 34) abortAddress abortBinding abortClosure state1 rfl
    stored nonzero atom capacity exhaustion noMutations outputRoom eventRoom
  have body := (child.append [.basic .return_]).before argsRun
  have wrapped := ((((body.label 0 []).append rest).label 1 []).native caller 1)
  have wrapped' : BrowserFailedExecution b
      ⟨s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] (toEList objectAtomBranch)]++rest)]],w⟩
      ⟨printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1),
        nameWorld (hitWorld w 34) (name.take (fuel-1)),.abort 1 0⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,objectAtomBranch,toEList,
      List.map_cons,List.map_nil,List.nil_append,List.cons_append,hitWorld,p,const32] using wrapped
  have failed := wrapped'.before (BrowserRun.tail pre (.internal enter))
  have exhausted : printExhaustedStore env.toPrintRuntime s fuel steps =
      printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1) := by
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  simpa only [exhausted,p] using failed

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_zero_fuel_failure
#print axioms SectorLisp.WasmBridge.object_atom_recursive_fuel_failure
