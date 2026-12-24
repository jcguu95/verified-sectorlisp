import SectorLispWasm.NameCorrect
import SectorLispWasm.CopyAtom

namespace SectorLisp.WasmBridge
open Wasm

/-- The original object closure, in addition to the proved name/output closures. -/
structure ObjectRuntime extends PrintRuntime where
  objectAddress : Nat
  objectBinding : inst.funcs[34]? = some objectAddress
  objectClosure : funcs[objectAddress]? = some
    (.funcNative inst (.tf [.i32,.i32] [.i32]) [] PrintBody.object)

def objectAtomBranch : Wasm.Expr := [.const (.int32 34),.call 3,.getLocal 0,.getLocal 1,.call 33,.return_]
def objectCheck : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result none) objectAtomBranch []]
def objectListArgs : Wasm.Expr := [.getLocal 0,.const (.int32 40),.getLocal 1,.call 35]

theorem object_body_exact : PrintBody.object = [.call 6] ++ objectCheck ++ objectListArgs := rfl

/-- Actual unsigned tag test selects the original atom block. -/
theorem object_atom_check (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) (atom : p.toNat < 32768) :
    ReduceTrans (s,f,toEList objectCheck)
      (s,f,[.basic (.block (.result none) objectAtomBranch)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) objectAtomBranch [])
  have read : ReduceTuple (s,f,toEList objectCheck) (s,f,[const32 p,const32 32768,cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = true := by
    change decide (p.toNat < 32768) = true
    simp only [atom,decide_true]
  have compare : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 1,branch]) := by
    have step : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step [branch]
  exact .tail (.tail (.tail .refl read) compare) (.simple (.ifTrue (by decide)))

/-- Real saved atom/register reads reach native name33 with its explicit return still pending. -/
theorem object_name_arguments (s : StoreRecord) (f : Frame) (p registers : I32)
    (savedP : f.locs[0]? = some (.int32 p))
    (savedRegisters : f.locs[1]? = some (.int32 registers)) :
    ReduceTrans (s,f,toEList [.getLocal 0,.getLocal 1,.call 33,.return_])
      (s,f,[const32 p,const32 registers,.basic (.call 33),.basic .return_]) := by
  have first : ReduceTuple (s,f,toEList [.getLocal 0,.getLocal 1,.call 33,.return_])
      (s,f,[const32 p,.basic (.getLocal 1),.basic (.call 33),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedP) [.basic (.getLocal 1),.basic (.call 33),.basic .return_]
  have second : ReduceTuple (s,f,[const32 p,.basic (.getLocal 1),.basic (.call 33),.basic .return_])
      (s,f,[const32 p,const32 registers,.basic (.call 33),.basic .return_]) :=
    reduce_context (Reduce.getLocal savedRegisters) [const32 p] [.basic (.call 33),.basic .return_] rfl
  exact .tail (.tail .refl first) second

/-- Full actual native object34 atom execution, including tick, hit34, recursive name and early return.
No object/name body execution premise is assumed. The list branch remains a separate obligation. -/
theorem object_atom_correct_frame (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env.toPrintRuntime fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+2 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],
        nameWorld (hitWorld w 34) name⟩ ∧
      PrintRuntimeState env.toPrintRuntime (fuel-(name.length+2))
        (steps+BitVec.ofNat 32 (name.length+2)) s' m ∧ s'.globals[1]? = s.globals[1]? ∧ PrintStoreFrame s s' := by
  let p := BitVec.ofNat 32 offset
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (registerWord registers)]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  let rest := toEList objectListArgs
  have positive : 0 < fuel := by omega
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
  obtain ⟨nameActs,s',nameRun,finalState,nameCount,nameFrame⟩ := name_correct_frame env.toPrintRuntime b s1 entry m (fuel-1)
    (steps+1) offset registers name (hitWorld w 34) state1 rfl stored nonzero atom capacity
    (by omega) noMutations outputRoom eventRoom
  have body := browser_run_trans argsRun (browser_run_append nameRun [.basic .return_])
  have wrapped := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have wrapped' : BrowserRun b ((hitActs ++ argsActs) ++ nameActs)
      ⟨s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] (toEList objectAtomBranch)] ++ rest)]],w⟩
      ⟨s',caller,[.local 1 entry [.label 1 [] ([.label 0 []
        [const32 (registerWord (AssemblyPrinter.nameRegisters name registers)),.basic .return_]] ++ rest)]],
        nameWorld (hitWorld w 34) name⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,objectAtomBranch,toEList,List.map_cons,List.map_nil,
      List.nil_append,List.cons_append,hitWorld,p,const32] using wrapped
  have result := BrowserRun.tail (browser_run_trans (BrowserRun.tail pre (.internal enter)) wrapped')
    (.internal (copy_atom_return s' caller entry (registerWord (AssemblyPrinter.nameRegisters name registers)) rest))
  have fuelEq : fuel-1-(name.length+1) = fuel-(name.length+2) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (name.length+1) = steps+BitVec.ofNat 32 (name.length+2) := by
    simpa only [Nat.add_assoc] using name_steps_add steps (name.length+1)
  rw [fuelEq,stepsEq] at finalState
  exact ⟨_,s',result,finalState,nameCount.trans (print_tick_count env.toPrintRuntime s fuel steps),(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans nameFrame⟩

/-- Original atom interface, retaining all previous conclusions and assumptions. -/
theorem object_atom_correct (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env.toPrintRuntime fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+2 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],
        nameWorld (hitWorld w 34) name⟩ ∧
      PrintRuntimeState env.toPrintRuntime (fuel-(name.length+2))
        (steps+BitVec.ofNat 32 (name.length+2)) s' m := by
  obtain ⟨acts,s',run,finalState,_,_⟩ := object_atom_correct_frame env b s caller m fuel steps offset registers name w
    state instanceEq stored nonzero atom capacity enoughFuel noMutations outputRoom eventRoom
  exact ⟨acts,s',run,finalState⟩

/-- Full atom object execution implements the original PrintObject atom rule and exact requests. -/
theorem object_atom_refines (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env.toPrintRuntime fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nameLookup : names offset = some name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+2 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s' w', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],
        w'⟩ ∧
      PrintRuntimeState env.toPrintRuntime (fuel-(name.length+2))
        (steps+BitVec.ofNat 32 (name.length+2)) s' m ∧
      AssemblyPrinter.PrintObject browserPrintContext semantic names (.atom offset)
        registers (AssemblyPrinter.nameRegisters name registers) (AssemblyPrinter.nameRequests browserPrintContext name) ∧
      w'.output = w.output ++ (AssemblyPrinter.nameRequests browserPrintContext name).map (fun r => extendedByte r.character) ∧
      w'.events = w.events ++ (AssemblyPrinter.nameRequests browserPrintContext name).map projectedRequest ∧
      w'.keys = w.keys ∧ w'.position = w.position ∧ w'.mutations = w.mutations := by
  obtain ⟨acts,s',run,finalState⟩ := object_atom_correct env b s caller m fuel steps offset registers name w
    state instanceEq stored nonzero atom capacity enoughFuel noMutations outputRoom eventRoom
  have observations := name_world_observations (hitWorld w 34) name
  exact ⟨acts,s',nameWorld (hitWorld w 34) name,run,finalState,
    AssemblyPrinter.PrintObject.atom nameLookup nonzero,observations⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_body_exact
#print axioms SectorLisp.WasmBridge.object_atom_check
#print axioms SectorLisp.WasmBridge.object_name_arguments
#print axioms SectorLisp.WasmBridge.object_atom_correct

#print axioms SectorLisp.WasmBridge.object_atom_refines

#print axioms SectorLisp.WasmBridge.object_atom_correct_frame
