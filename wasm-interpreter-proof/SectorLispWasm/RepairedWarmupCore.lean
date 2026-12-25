import SectorLispWasm.RepairedEvalRuntime
import SectorLispWasm.InitialProfiles
import SectorLispWasm.HostNative

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader.WarmupCore
open Wasm SlispCompiler.Wasm

def choice : Wasm.Expr :=
  [.getGlobal 5,.getGlobal 0,.relop .i32 (.i (.gt .u)),
   .if_ (.result (some .i32)) [.getGlobal 5] [.getGlobal 0]]

def entryCode : Wasm.Expr := [.const (.int32 65536),.const (.int32 8)] ++ choice ++
  [.binop .i32 (.i .mul),.binop .i32 (.i .add),.setGlobal 9]

theorem body : RunBody.body = entryCode ++ [.const (.int32 0),.const (.int32 0),.call 22] := rfl

/-- Actual native36 chooses max(heap_limit, initial_count); initial_count is
zero in this direct interpreter. Both branches, including heap_limit zero, are proved. -/
theorem limit_choice (env : ReadRuntime) (s : StoreRecord) (f : Frame)
    (instanceEq : f.inst = env.inst)
    (initialIndex : env.inst.globs[0]? = some 0)
    (initial : s.globals[0]? = some ⟨.immut,.int32 0⟩)
    (limit : s.globals[5]? = some {env.heapLimitTemplate with val := .int32 (BitVec.ofNat 32 env.heapLimit)}) :
    ReduceTrans (s,f,toEList choice) (s,f,[const32 (BitVec.ofNat 32 env.heapLimit)]) := by
  let branch : AdministrativeInstruction := .basic (.if_ (.result (some .i32)) [.getGlobal 5] [.getGlobal 0])
  let relation : AdministrativeInstruction := .basic (.relop .i32 (.i (.gt .u)))
  have read5 := global_read_step s f 5 5 _
    (by rw [instanceEq]; exact env.heapLimitBinding) limit
  have read0 := global_read_step s f 0 0 _
    (by rw [instanceEq]; exact initialIndex) initial
  have first : ReduceTuple (s,f,toEList choice)
      (s,f,[const32 (BitVec.ofNat 32 env.heapLimit),.basic (.getGlobal 0),relation,branch]) :=
    reduce_append read5 [.basic (.getGlobal 0),relation,branch]
  have second : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 env.heapLimit),.basic (.getGlobal 0),relation,branch])
      (s,f,[const32 (BitVec.ofNat 32 env.heapLimit),const32 0,relation,branch]) :=
    reduce_context read0 [const32 (BitVec.ofNat 32 env.heapLimit)] [relation,branch] rfl
  have comparison : appRelop (.i (.gt .u)) (.int32 (BitVec.ofNat 32 env.heapLimit)) (.int32 0) =
      decide (0 < env.heapLimit) := by
    change decide ((BitVec.ofNat 32 env.heapLimit).toNat > (0:I32).toNat) = _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt env.heapLimitFits]
    rfl
  have third : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 env.heapLimit),const32 0,relation,branch])
      (s,f,[const32 (wasmBool (decide (0 < env.heapLimit))),branch]) := by
    have step : Reduce s f [const32 (BitVec.ofNat 32 env.heapLimit),const32 0,relation]
        s f [const32 (wasmBool (decide (0 < env.heapLimit)))] := by
      simpa only [relation,comparison,const32] using
        (Reduce.simple (ReduceSimple.relop (v1 := .int32 (BitVec.ofNat 32 env.heapLimit))
          (v2 := .int32 0) (t := .i32) (op := .i (.gt .u)) rfl rfl rfl))
    exact reduce_append step [branch]
  have start : ReduceTrans (s,f,toEList choice)
      (s,f,[const32 (wasmBool (decide (0 < env.heapLimit))),branch]) :=
    .tail (.tail (.tail .refl first) second) third
  by_cases positive : 0 < env.heapLimit
  · have select : ReduceTuple (s,f,[const32 (wasmBool (decide (0 < env.heapLimit))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.getGlobal 5])]) := by
      simpa [ReduceTuple,branch,wasmBool,positive,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifTrue (n := (1:I32))
          (tf := .result (some .i32)) (e1s := [.getGlobal 5]) (e2s := [.getGlobal 0]) (by decide)) :
          Reduce s f [const32 1,branch] s f [.basic (.block (.result (some .i32)) [.getGlobal 5])])
    exact (start.tail select).trans (value_block_execution (body := [.getGlobal 5]) (value := .int32 (BitVec.ofNat 32 env.heapLimit)) (.tail .refl read5))
  · have zero : env.heapLimit = 0 := by omega
    have select : ReduceTuple (s,f,[const32 (wasmBool (decide (0 < env.heapLimit))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.getGlobal 0])]) := by
      simpa [ReduceTuple,branch,wasmBool,positive,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifFalse (n := (0:I32))
          (tf := .result (some .i32)) (e1s := [.getGlobal 5]) (e2s := [.getGlobal 0]) rfl) :
          Reduce s f [const32 0,branch] s f [.basic (.block (.result (some .i32)) [.getGlobal 0])])
    have run0 : ReduceTrans (s,f,[.basic (.getGlobal 0)]) (s,f,[const32 0]) := .tail .refl read0
    have branchRun := value_block_execution (body := [.getGlobal 0]) (value := .int32 0) run0
    simpa only [ReduceTrans,const32,zero,BitVec.ofNat_eq_ofNat] using (start.tail select).trans branchRun

/-- Actual scratch update retains every shared READ field, including memory. -/
theorem after_scratch {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending old fresh : I32}
    {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending old s m) :
    ReadRuntimeState env count fuel finish steps cache pending fresh
      (writeGlobal s 9 {env.scratchTemplate with val := .int32 old} (.int32 fresh)) m := by
  have other (i : Nat) (different : 9 ≠ i) :
      (writeGlobal s 9 {env.scratchTemplate with val := .int32 old} (.int32 fresh)).globals[i]? = s.globals[i]? :=
    global_write_other _ _ _ _ _ different
  refine ⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,?_,?_,?_,state.finishBound⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · rw [other 7 (by decide)]; exact state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · exact global_write_lookup _ _ _ _ state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup

/-- Entire original native36 entryCode: both limit branches, exact arithmetic and
actual global9 write. No memory access or future callee run is assumed. -/
theorem scratch_prefix (env : ReadRuntime) (s : StoreRecord) (f : Frame) (m : Memory)
    (count fuel finish : Nat) (steps cache pending old : I32)
    (state : ReadRuntimeState env count fuel finish steps cache pending old s m)
    (instanceEq : f.inst = env.inst) (initialIndex : env.inst.globs[0]? = some 0)
    (initial : s.globals[0]? = some ⟨.immut,.int32 0⟩) :
    ReduceTrans (s,f,toEList entryCode)
      (writeGlobal s 9 {env.scratchTemplate with val := .int32 old}
        (.int32 (BitVec.ofNat 32 (cellAddress env.heapLimit))),f,[]) := by
  let multiply : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let assign : AdministrativeInstruction := .basic (.setGlobal 9)
  have chosen := reduceTrans_context (limit_choice env s f instanceEq initialIndex initial state.heapLimitLookup)
    [const32 65536,const32 8] [multiply,add,assign] rfl
  have mul : ReduceTuple (s,f,[const32 65536,const32 8,const32 (BitVec.ofNat 32 env.heapLimit),multiply,add,assign])
      (s,f,[const32 65536,const32 ((8:I32)*BitVec.ofNat 32 env.heapLimit),add,assign]) :=
    reduce_context (mul_step s f 8 (BitVec.ofNat 32 env.heapLimit)) [const32 65536] [add,assign] rfl
  have sum : ReduceTuple (s,f,[const32 65536,const32 ((8:I32)*BitVec.ofNat 32 env.heapLimit),add,assign])
      (s,f,[const32 (BitVec.ofNat 32 (cellAddress env.heapLimit)),assign]) := by
    have arithmetic : (65536:I32) + 8*BitVec.ofNat 32 env.heapLimit = BitVec.ofNat 32 (cellAddress env.heapLimit) := by
      rw [BitVec.mul_comm]; exact alloc_address_word _
    simpa only [ReduceTuple,arithmetic,add,List.cons_append,List.nil_append] using reduce_append (add_step s f 65536 (8*BitVec.ofNat 32 env.heapLimit)) [assign]
  have write : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (cellAddress env.heapLimit)),assign])
      (writeGlobal s 9 {env.scratchTemplate with val := .int32 old}
        (.int32 (BitVec.ofNat 32 (cellAddress env.heapLimit))),f,[]) :=
    global_write_step s f 9 9 _ _ (by rw [instanceEq]; exact env.scratchBinding) state.scratchLookup
  have full := ((chosen.tail mul).tail sum).tail write
  simpa only [ReduceTrans,entryCode,toEList,List.map_append,List.map_cons,List.map_nil,choice,
    multiply,add,assign,const32,List.append_assoc,List.cons_append,List.nil_append] using full

/-- Complete actual native36 invocation, scratch prefix, Eval22 NIL tick/hit
and caller return. The caller supplies concrete state and closure data only;
this theorem constructs every machine and host step. -/
theorem run_call (env : EvalRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (count finish : Nat) (steps cache pending old : I32)
    (state : ReadRuntimeState env.toReadRuntime count 1 finish steps cache pending old s m)
    (instanceEq : caller.inst = env.inst) (initialIndex : env.inst.globs[0]? = some 0)
    (initial : s.globals[0]? = some ⟨.immut,.int32 0⟩)
    (binding : env.inst.funcs[36]? = some 36)
    (closure : env.funcs[36]? = some (.funcNative env.inst (.tf [] [.i32]) [] RunBody.body)) :
    let ready := writeGlobal s 9 {env.scratchTemplate with val := .int32 old}
      (.int32 (BitVec.ofNat 32 (cellAddress env.heapLimit)))
    ∃ actions, BrowserRun b actions ⟨s,caller,[.basic (.call 36)],w⟩
      ⟨scanTickStore env.toScanRuntime ready 1 steps,caller,[const32 0],hitWorld w 0⟩ ∧
    ReadRuntimeState env.toReadRuntime count 0 finish (steps+1) cache pending
      (BitVec.ofNat 32 (cellAddress env.heapLimit))
      (scanTickStore env.toScanRuntime ready 1 steps) m := by
  dsimp only
  let word := BitVec.ofNat 32 (cellAddress env.heapLimit)
  let ready := writeGlobal s 9 {env.scratchTemplate with val := .int32 old} (.int32 word)
  let frame : Frame := { inst := env.inst, locs := [] }
  have prefixRun := reduceTrans_append
    (scratch_prefix env.toReadRuntime s frame m count 1 finish steps cache pending old
      state rfl initialIndex initial) [const32 0,const32 0,.basic (.call 22)]
  obtain ⟨prefixActions,prefixBrowser,_⟩ := browser_run_of_reduceTrans prefixRun b w
  have readyState : ReadRuntimeState env.toReadRuntime count 1 finish steps cache pending word ready m :=
    after_scratch state
  obtain ⟨nilActions,nilRun,finished⟩ := eval_nil_call env.toReadRuntime b ready frame m w
    count 1 finish steps cache pending word (.atom 0) 22 env.evalAddress [.i32] 0 EvalBody.evalRest
    readyState (by decide) rfl env.evalBinding env.evalClosure
  have bodyRun : BrowserRun b (prefixActions++nilActions)
      ⟨s,frame,toEList RunBody.body,w⟩
      ⟨scanTickStore env.toScanRuntime ready 1 steps,frame,[const32 0],hitWorld w 0⟩ := by
    simpa only [body,toEList,List.map_append,List.map_cons,List.map_nil,
      List.nil_append,word,ready,frame,const32,runtimeWord,SlispCompiler.pointerWord]
      using browser_run_trans prefixBrowser nilRun
  have native := browser_call_native_execution b s (scanTickStore env.toScanRuntime ready 1 steps)
    w (hitWorld w 0) caller frame env.inst 36 36 [] [.i32] [] RunBody.body [] [.int32 0]
    (prefixActions++nilActions) (by rw [instanceEq]; exact binding)
    (by rw [state.funcs]; exact closure) rfl rfl bodyRun
  refine ⟨[.internal,.internal] ++ (prefixActions++nilActions) ++ [.internal,.internal],?_,?_⟩
  · simpa only [vToEList,List.map_nil,List.map_cons,List.nil_append,const32,word,ready] using native
  · simpa only [Nat.sub_self,word,ready] using finished

end SectorLisp.WasmBridge.RepairedReader.WarmupCore
#print axioms SectorLisp.WasmBridge.RepairedReader.WarmupCore.body
#print axioms SectorLisp.WasmBridge.RepairedReader.WarmupCore.limit_choice
#print axioms SectorLisp.WasmBridge.RepairedReader.WarmupCore.after_scratch
#print axioms SectorLisp.WasmBridge.RepairedReader.WarmupCore.scratch_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.WarmupCore.run_call
