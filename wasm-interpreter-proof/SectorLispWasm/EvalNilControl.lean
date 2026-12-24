import SectorLispWasm.EvalBody
import SectorLispWasm.ReadMutualCorrect

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual get_local/eqz/if sequence selects the native NIL early-return branch. -/
theorem eval_nil_check (s : StoreRecord) (f : Frame) (rule : I32)
    (saved : f.locs[0]?=some (.int32 0)) :
    ReduceTrans (s,f,toEList (EvalBody.nilCheck rule))
      (s,f,[.basic (.block (.result none) (EvalBody.nilBranch rule))]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) (EvalBody.nilBranch rule) [])
  have read : ReduceTuple (s,f,toEList (EvalBody.nilCheck rule))
      (s,f,[const32 0,.basic (.testop .i32 .eqz),branch]) := by
    simpa only [ReduceTuple,EvalBody.nilCheck,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32,branch] using
      reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have test : ReduceTuple (s,f,[const32 0,.basic (.testop .i32 .eqz),branch])
      (s,f,[const32 1,branch]) := by
    have zero : wasmBool (Int.ieqz (0:I32))=(1:I32) := by decide +kernel
    have base : Reduce s f [const32 0,.basic (.testop .i32 .eqz)] s f [const32 1] := by
      simpa only [const32,zero] using (Reduce.simple (ReduceSimple.testopI32 (c:=0)) : Reduce s f _ s f _)
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append base [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) (EvalBody.nilBranch rule))]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) test) select

/-- The NIL body performs only its actual hit bookkeeping and the constant/return continuation. -/
theorem eval_nil_after_tick (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (rule : I32) (address : Nat) (rest : List AdministrativeInstruction)
    (saved : f.locs[0]?=some (.int32 0)) (binding : f.inst.funcs[3]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck rule)++rest)]],w⟩
      ⟨s,caller,[const32 0],hitWorld w rule⟩ := by
  obtain ⟨checkActions,check,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_native_context (reduceTrans_append (eval_nil_check s f rule saved) rest) caller 1) b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) (EvalBody.nilBranch rule))]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList (EvalBody.nilBranch rule))]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w address rule binding closure
  have body : BrowserRun b hitActions ⟨s,f,toEList (EvalBody.nilBranch rule),w⟩
      ⟨s,f,[const32 0,.basic .return_],hitWorld w rule⟩ := by
    simpa only [hitWorld,EvalBody.nilBranch,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,appendBrowserConfig,const32] using
      browser_run_append hit [const32 0,.basic .return_]
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail check (.internal enter)) wrapped)
    (.internal (copy_atom_return s caller f 0 rest))⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.eval_nil_check
#print axioms SectorLisp.WasmBridge.eval_nil_after_tick
