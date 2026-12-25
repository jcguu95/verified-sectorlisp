import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalQuote
import SectorLispWasm.RepairedEvalIndexControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def evalCellAddress : Wasm.Expr := [.getLocal 0,.call 9,.drop]
def evalCellIndex : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.binop .i32 (.i .sub),
  .const (.int32 2),.binop .i32 (.i (.shr .u)),.setLocal 2]
def evalDynamicArguments : Wasm.Expr := [.getLocal 0,.getLocal 1,.call 21]
def evalCellFrame (inst : Instance) (index : Nat) (environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord (.cell index)),.int32 (runtimeWord environment),.int32 0]}

theorem eval_cell_rest_exact : EvalBody.evalRest=evalSymbolCheck++evalCellAddress++evalCellIndex++evalIndexCheck++evalDynamicArguments := rfl

/-- Cell pointers execute the empty symbol branch. -/
theorem eval_cell_symbol_check (s : StoreRecord) (f : Frame) (index : Nat)
    (saved : f.locs[0]?=some (.int32 (runtimeWord (.cell index)))) (encoded : Encodable (.cell index)) :
    ReduceTrans (s,f,toEList evalSymbolCheck) (s,f,[]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalBody.symbolBranch [])
  have read : ReduceTuple (s,f,toEList evalSymbolCheck)
      (s,f,[const32 (runtimeWord (.cell index)),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]
  have compare : ReduceTuple
      (s,f,[const32 (runtimeWord (.cell index)),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch])
      (s,f,[const32 0,branch]) := by
    have unit : wasmBool (atomBool (.cell index))=(0:I32) := rfl
    simpa only [ReduceTuple,unit,List.cons_append,List.nil_append] using
      reduce_append (atom_machine_step encoded s f) [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have selected : ReduceTrans (s,f,toEList evalSymbolCheck) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) compare) select
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- The actual index arithmetic writes local2; static dispatch is checked separately. -/
theorem eval_cell_index_execution (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]?=some (.int32 p)) (locals : 2<f.locs.length) :
    ReduceTrans (s,f,toEList evalCellIndex) (s,setLocalFrame f 2 (.int32 (copyIndex p)),[]) := by
  let sub : AdministrativeInstruction:=.basic (.binop .i32 (.i .sub))
  let shr : AdministrativeInstruction:=.basic (.binop .i32 (.i (.shr .u)))
  let put : AdministrativeInstruction:=.basic (.setLocal 2)
  have read : ReduceTuple (s,f,toEList evalCellIndex) (s,f,[const32 p,const32 32768,sub,const32 2,shr,put]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,sub,const32 2,shr,put]
  have subtract : ReduceTuple (s,f,[const32 p,const32 32768,sub,const32 2,shr,put])
      (s,f,[const32 (p-32768),const32 2,shr,put]) :=
    reduce_append (sub_step s f p 32768) [const32 2,shr,put]
  have shift : ReduceTuple (s,f,[const32 (p-32768),const32 2,shr,put]) (s,f,[const32 (copyIndex p),put]) :=
    reduce_append (copy_index_shift s f p) [put]
  have assign : ReduceTuple (s,f,[const32 (copyIndex p),put]) (s,setLocalFrame f 2 (.int32 (copyIndex p)),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl read) subtract) shift) assign

/-- Complete cell Eval continuation: source-derived addr9 guard, local2 arithmetic,
zero-count static skip and actual dynamic21 arguments. -/
theorem eval_cell_after_tick (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (index : Nat)
    (environment function arguments : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st (.cell index)=some (function,arguments)) :
    ReduceTrans (s,evalCellFrame env.inst index environment,toEList (EvalBody.nilCheck 0++EvalBody.evalRest))
      (s,setLocalFrame (evalCellFrame env.inst index environment) 2 (.int32 (copyIndex (runtimeWord (.cell index)))),
        [const32 (runtimeWord (.cell index)),const32 (runtimeWord environment),.basic (.call 21)]) := by
  let f:=evalCellFrame env.inst index environment
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell index))))
  have allocated : index<st.data.next := memory.domain index function arguments found
  have encoded : Encodable (.cell index) := memory.width index allocated
  have check:=eval_nonzero_check s f (runtimeWord (.cell index)) 0 (by simp [f,evalCellFrame])
    (assoc_cell_nonzero index encoded)
  have symbol:=eval_cell_symbol_check s f index (by simp [f,evalCellFrame]) encoded
  have addr:=addr_cell_call_correct env.field.toAddrRuntime s f index st.data.next
    {env.countTemplate with val:=.int32 (BitVec.ofNat 32 st.data.next)}
    (by simp [f,evalCellFrame]; exact env.fieldInst.symm) (state.funcs.trans env.fieldFuncs.symm)
    (by rw [env.fieldCount]; exact state.countLookup) rfl encoded state.countFits allocated
  have load : ReduceTuple (s,f,toEList evalCellAddress)
      (s,f,[const32 (runtimeWord (.cell index)),.basic (.call 9),.basic .drop]) :=
    reduce_append (Reduce.getLocal (by simp [f,evalCellFrame])) [.basic (.call 9),.basic .drop]
  have drop : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (cellAddress index)),.basic .drop]) (s,f,[]) :=
    .simple .drop
  have address : ReduceTrans (s,f,toEList evalCellAddress) (s,f,[]) :=
    ((FromMathlib.Relation.ReflTransGen.tail .refl load).trans (reduceTrans_append addr [.basic .drop])).tail drop
  have arithmetic:=eval_cell_index_execution s f (runtimeWord (.cell index)) (by simp [f,evalCellFrame]) (by simp [f,evalCellFrame])
  have skipped:=eval_zero_index_check s ready (copyIndex (runtimeWord (.cell index)))
    {env.initialTemplate with val:=.int32 0}
    (by simp [ready,f,setLocalFrame,evalCellFrame]) env.initialBinding state.initialLookup rfl
  have load0 : ReduceTuple (s,ready,toEList evalDynamicArguments)
      (s,ready,[const32 (runtimeWord (.cell index)),.basic (.getLocal 1),.basic (.call 21)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,f,setLocalFrame,evalCellFrame])) [.basic (.getLocal 1),.basic (.call 21)]
  have load1 : ReduceTuple (s,ready,[const32 (runtimeWord (.cell index)),.basic (.getLocal 1),.basic (.call 21)])
      (s,ready,[const32 (runtimeWord (.cell index)),const32 (runtimeWord environment),.basic (.call 21)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,f,setLocalFrame,evalCellFrame]))
      [const32 (runtimeWord (.cell index))] [.basic (.call 21)] rfl
  have args : ReduceTrans (s,ready,toEList evalDynamicArguments)
      (s,ready,[const32 (runtimeWord (.cell index)),const32 (runtimeWord environment),.basic (.call 21)]) :=
    .tail (.tail .refl load0) load1
  have run:=(reduceTrans_append check (toEList EvalBody.evalRest)).trans
    ((reduceTrans_append symbol (toEList (evalCellAddress++evalCellIndex++evalIndexCheck++evalDynamicArguments))).trans
    ((reduceTrans_append address (toEList (evalCellIndex++evalIndexCheck++evalDynamicArguments))).trans
    ((reduceTrans_append arithmetic (toEList (evalIndexCheck++evalDynamicArguments))).trans
    ((reduceTrans_append skipped (toEList evalDynamicArguments)).trans args))))
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,
    eval_cell_rest_exact,f,ready] using run

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_cell_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_cell_symbol_check
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_cell_index_execution
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_cell_after_tick
