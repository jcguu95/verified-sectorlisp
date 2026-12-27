import SectorLispWasm.ObjectFuelFailure
import SectorLispWasm.NameRecursiveHostFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Complete atom object34 constructs its tick/hit, every successful name33
prefix and the next actual output/event exception. The original object/name
frames and return/list suffixes stay pending. Initial bounds/no mutations are
explicit; no child failure or future native run is assumed. This is a concrete
recursive PRINT failure path, not all list/Apply/GC/initialized host failures. -/
theorem object_atom_recursive_host_limit_failure (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (printed : List X86.Byte) (byte : X86.Byte)
    (tail : List X86.Byte) (w : HostWorld) (event : Bool)
    (state : PrintRuntimeState env.toPrintRuntime fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tail))
    (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+2≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld w 34) printed).events.length
      else 262144≤(nameWorld (hitWorld w 34) printed).output.length) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+2))
        (nameWorld (hitWorld w 34) printed) byte) := by
  have positive : 0<fuel := by omega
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
  have child := name_recursive_host_limit_failure env.toPrintRuntime b s1 entry m (fuel-1) (steps+1)
    offset registers printed byte tail (hitWorld w 34) event state1 rfl stored nonzero atom capacity
    (by omega) noMutations outputRoom eventRoom full
  have body := (child.append [.basic .return_]).before argsRun
  have wrapped := ((((body.label 0 []).append rest).label 1 []).native caller 1)
  have wrapped' : BrowserFailedExecution b
      ⟨s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] (toEList objectAtomBranch)]++rest)]],w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s1 (fuel-1) (steps+1) (printed.length+1))
        (nameWorld (hitWorld w 34) printed) byte) := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,objectAtomBranch,toEList,
      List.map_cons,List.map_nil,List.nil_append,List.cons_append,hitWorld,p,const32] using wrapped
  have failed := wrapped'.before (BrowserRun.tail pre (.internal enter))
  simpa only [printPrefixStore,s1,p] using failed

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_atom_recursive_host_limit_failure
