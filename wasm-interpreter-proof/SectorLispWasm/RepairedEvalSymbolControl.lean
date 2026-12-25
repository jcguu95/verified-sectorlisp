import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPairlisCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def evalSymbolCheck : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result none) EvalBody.symbolBranch []]
def evalAfterSymbol : Wasm.Expr := EvalBody.evalRest.drop 4

theorem eval_symbol_rest_exact : EvalBody.evalRest=evalSymbolCheck++evalAfterSymbol := rfl

def evalSymbolFrame (inst : Instance) (symbol : Nat) (environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord environment),.int32 0]}

/-- Actual NIL check executes its empty branch for any nonzero encoded argument. -/
theorem eval_nonzero_check (s : StoreRecord) (f : Frame) (p rule : I32)
    (saved : f.locs[0]?=some (.int32 p)) (nonzero : p≠0) :
    ReduceTrans (s,f,toEList (EvalBody.nilCheck rule)) (s,f,[]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) (EvalBody.nilBranch rule) [])
  have read : ReduceTuple (s,f,toEList (EvalBody.nilCheck rule))
      (s,f,[const32 p,.basic (.testop .i32 .eqz),branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have zero : wasmBool (Int.ieqz p)=0 := by
    simp [Int.ieqz,Int.ieq,Int.zero,wasmBool]; exact Ne.symm nonzero
  have test : ReduceTuple (s,f,[const32 p,.basic (.testop .i32 .eqz),branch]) (s,f,[const32 0,branch]) := by
    simpa only [ReduceTuple,const32,zero,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c:=p))) [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have selected : ReduceTrans (s,f,toEList (EvalBody.nilCheck rule)) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) test) select
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- Actual unsigned tag comparison selects the symbol branch from the source atom encoding. -/
theorem eval_symbol_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (saved : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol)))) (encoded : Encodable (.atom symbol)) :
    ReduceTrans (s,f,toEList evalSymbolCheck)
      (s,f,[.basic (.block (.result none) EvalBody.symbolBranch)]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalBody.symbolBranch [])
  have read : ReduceTuple (s,f,toEList evalSymbolCheck)
      (s,f,[const32 (runtimeWord (.atom symbol)),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]
  have compare : ReduceTuple
      (s,f,[const32 (runtimeWord (.atom symbol)),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch])
      (s,f,[const32 1,branch]) := by
    have unit : wasmBool (atomBool (.atom symbol))=(1:I32) := rfl
    simpa only [ReduceTuple,unit,List.cons_append,List.nil_append] using
      reduce_append (atom_machine_step encoded s f) [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) EvalBody.symbolBranch)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) compare) select

/-- Symbol source arguments are loaded in the actual assoc13 order, without assuming its run. -/
theorem eval_symbol_arguments (s : StoreRecord) (f : Frame) (key environment : I32)
    (savedKey : f.locs[0]?=some (.int32 key)) (savedEnv : f.locs[1]?=some (.int32 environment)) :
    ReduceTrans (s,f,toEList [.getLocal 0,.getLocal 1,.call 13,.return_])
      (s,f,[const32 key,const32 environment,.basic (.call 13),.basic .return_]) := by
  have readKey : ReduceTuple (s,f,toEList [.getLocal 0,.getLocal 1,.call 13,.return_])
      (s,f,[const32 key,.basic (.getLocal 1),.basic (.call 13),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedKey) [.basic (.getLocal 1),.basic (.call 13),.basic .return_]
  have readEnv : ReduceTuple (s,f,[const32 key,.basic (.getLocal 1),.basic (.call 13),.basic .return_])
      (s,f,[const32 key,const32 environment,.basic (.call 13),.basic .return_]) :=
    reduce_context (Reduce.getLocal savedEnv) [const32 key] [.basic (.call 13),.basic .return_] rfl
  exact .tail (.tail .refl readKey) readEnv

/-- Native tick/NIL check and tag selection reach the symbol early-return branch. -/
theorem eval_symbol_entry (env : AssocRuntime) (b : HostBindings) (count fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (symbol : Nat) (environment : Ptr)
    (state : ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) (different : symbol≠0)
    (encoded : Encodable (.atom symbol)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment),.basic (.call 22)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (evalSymbolFrame env.inst symbol environment)
          [.label 1 [] ([.basic (.block (.result none) EvalBody.symbolBranch)]++toEList evalAfterSymbol)]],w⟩ := by
  let f:=evalSymbolFrame env.inst symbol environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state positive caller instanceEq 22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord environment)]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment),.basic (.call 22)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [s1,f,vToEList,nZeros,evalSymbolFrame,const32,Int.zero,bitzero] using native
  have nonzero : runtimeWord (.atom symbol)≠0 := by
    have zero : runtimeWord (.atom 0)=0 := rfl
    intro equal
    have atoms:=runtimeWord_injective encoded (by change 0<32768; decide : Encodable (.atom 0)) (equal.trans zero.symm)
    cases atoms; exact different rfl
  have check:=eval_nonzero_check s1 f (runtimeWord (.atom symbol)) 0 (by simp [f,evalSymbolFrame]) nonzero
  have selection:=eval_symbol_select s1 f symbol (by simp [f,evalSymbolFrame]) encoded
  have rest : ReduceTrans (s1,f,toEList EvalBody.evalRest)
      (s1,f,[.basic (.block (.result none) EvalBody.symbolBranch)]++toEList evalAfterSymbol) := by
    simpa only [ReduceTrans,ReduceTuple,eval_symbol_rest_exact,toEList,List.map_append] using
      reduceTrans_append selection (toEList evalAfterSymbol)
  have body : ReduceTrans (s1,f,toEList (EvalBody.nilCheck 0++EvalBody.evalRest))
      (s1,f,[.basic (.block (.result none) EvalBody.symbolBranch)]++toEList evalAfterSymbol) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
      (reduceTrans_append check (toEList EvalBody.evalRest)).trans rest
  obtain ⟨actions,browser,_⟩:=browser_run_of_reduceTrans (entered.trans (reduceTrans_native_context body caller 1)) b w
  exact ⟨actions,browser⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_nonzero_check
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_select
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_entry
