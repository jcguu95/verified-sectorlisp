import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluatorRuntime

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

def evalIndexCheck : Wasm.Expr := [.getLocal 2,.getGlobal 0,.relop .i32 (.i (.lt .u)),
  .if_ (.result none) EvalBody.indexedBranch []]

/-- Every unsigned index is outside a zero initial-count; the real indexed branch
executes the empty block, rather than calling through the table. -/
theorem eval_zero_index_check (s : StoreRecord) (f : Frame) (index : I32) (g : Global)
    (saved : f.locs[2]?=some (.int32 index)) (binding : f.inst.globs[0]?=some 0)
    (lookup : s.globals[0]?=some g) (value : g.val=.int32 0) :
    ReduceTrans (s,f,toEList evalIndexCheck) (s,f,[]) := by
  let cmp : AdministrativeInstruction:=.basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalBody.indexedBranch [])
  have read : ReduceTuple (s,f,toEList evalIndexCheck)
      (s,f,[const32 index,.basic (.getGlobal 0),cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.getGlobal 0),cmp,branch]
  have globalRead : ReduceTuple (s,f,[const32 index,.basic (.getGlobal 0),cmp,branch])
      (s,f,[const32 index,const32 0,cmp,branch]) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_context (global_read_step s f 0 0 g binding lookup) [const32 index] [cmp,branch] rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 index) (.int32 0)=false := by
    change decide (index.toNat<0)=false; simp
  have compare : ReduceTuple (s,f,[const32 index,const32 0,cmp,branch]) (s,f,[const32 0,branch]) := by
    have step : Reduce s f [const32 index,const32 0,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 index) (.int32 0)))] :=
      .simple (ReduceSimple.relop (v1:=.int32 index) (v2:=.int32 0) (t:=.i32) (op:=.i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have selected : ReduceTrans (s,f,toEList evalIndexCheck) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail (.tail .refl read) globalRead) compare) select
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_zero_index_check
