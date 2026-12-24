import SectorLispWasm.PutControl
import SectorLispWasm.Arithmetic

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete original put closure; inherited output bindings assume no execution theorem. -/
structure PutRuntime extends OutputRuntime where
  putAddress : Nat
  putBinding : inst.funcs[32]? = some putAddress
  putClosure : funcs[putAddress]? = some (.funcNative inst (.tf [.i32,.i32] [.i32]) [] IoBody.put)

def putShift : Wasm.Expr := [.getLocal 0,.const (.int32 16),.binop .i32 (.i (.shr .u))]
def putSelect : Wasm.Expr := [.getLocal 1,.const (.int32 13),.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 10)] [.getLocal 1]]
def putFinish : Wasm.Expr := [.binop .i32 (.i .add),.const (.int32 16),
  .binop .i32 (.i .shl),.binop .i32 (.i .or)]
def putSuffix : Wasm.Expr := putShift ++ [.const (.int32 3584)] ++ putSelect ++ putFinish
def putWord (registers byte : I32) : I32 :=
  (registers >>> 16) ||| ((3584 + normalizedCharacter byte) <<< 16)

theorem put_body_exact : IoBody.put = [.getLocal 1,.call 24] ++ putSuffix := rfl

theorem shr16_step (s : StoreRecord) (f : Frame) (x : I32) :
    Reduce s f [const32 x,const32 16,.basic (.binop .i32 (.i (.shr .u)))]
      s f [const32 (x >>> 16)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

theorem shl16_step (s : StoreRecord) (f : Frame) (x : I32) :
    Reduce s f [const32 x,const32 16,.basic (.binop .i32 (.i .shl))]
      s f [const32 (x <<< 16)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

theorem or_step (s : StoreRecord) (f : Frame) (x y : I32) :
    Reduce s f [const32 x,const32 y,.basic (.binop .i32 (.i .or))]
      s f [const32 (x ||| y)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

/-- Original unsigned shift reads the pre-call packed registers. -/
theorem put_shift_execution (s : StoreRecord) (f : Frame) (registers : I32)
    (saved : f.locs[0]? = some (.int32 registers)) :
    ReduceTrans (s,f,toEList putShift) (s,f,[const32 (registers >>> 16)]) := by
  have read : ReduceTuple (s,f,toEList putShift)
      (s,f,[const32 registers,const32 16,.basic (.binop .i32 (.i (.shr .u)))]) := by
    exact reduce_append (Reduce.getLocal saved) [const32 16,.basic (.binop .i32 (.i (.shr .u)))]
  exact .tail (.tail .refl read) (shr16_step s f registers)

/-- The exact final add/shift/or instructions form the new packed AX/DX pair. -/
theorem put_finish_execution (s : StoreRecord) (f : Frame) (registers byte : I32) :
    ReduceTrans (s,f,[const32 (registers >>> 16),const32 3584,
      const32 (normalizedCharacter byte)] ++ toEList putFinish)
      (s,f,[const32 (putWord registers byte)]) := by
  let low := registers >>> 16
  let high := (3584 : I32) + normalizedCharacter byte
  let shl : AdministrativeInstruction := .basic (.binop .i32 (.i .shl))
  let join : AdministrativeInstruction := .basic (.binop .i32 (.i .or))
  have add : ReduceTuple
      (s,f,[const32 (registers >>> 16),const32 3584,const32 (normalizedCharacter byte)] ++ toEList putFinish)
      (s,f,[const32 low,const32 high,const32 16,shl,join]) := by
    simpa only [ReduceTuple,putFinish,toEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append,low,high,shl,join] using
      reduce_context (add_step s f 3584 (normalizedCharacter byte)) [const32 low] [const32 16,shl,join] rfl
  have shift : ReduceTuple (s,f,[const32 low,const32 high,const32 16,shl,join])
      (s,f,[const32 low,const32 (high <<< 16),join]) := by
    simpa only [ReduceTuple,shl,List.cons_append,List.nil_append] using
      reduce_context (shl16_step s f high) [const32 low] [join] rfl
  have finish : ReduceTuple (s,f,[const32 low,const32 (high <<< 16),join])
      (s,f,[const32 (putWord registers byte)]) := or_step s f low (high <<< 16)
  exact .tail (.tail (.tail .refl add) shift) finish

/-- Complete original pure put suffix, including its typed CR result block. -/
theorem put_suffix_execution (s : StoreRecord) (f : Frame) (registers byte : I32)
    (savedRegisters : f.locs[0]? = some (.int32 registers))
    (savedByte : f.locs[1]? = some (.int32 byte)) :
    ReduceTrans (s,f,toEList putSuffix) (s,f,[const32 (putWord registers byte)]) := by
  have shifted := reduceTrans_append (put_shift_execution s f registers savedRegisters)
    (toEList ([.const (.int32 3584)] ++ putSelect ++ putFinish))
  have selected := reduceTrans_context (put_character_selection s f byte savedByte)
    [const32 (registers >>> 16),const32 3584] (toEList putFinish) rfl
  have combined : ReduceTrans (s,f,toEList putSuffix)
      (s,f,[const32 (registers >>> 16),const32 3584,const32 (normalizedCharacter byte)] ++ toEList putFinish) := by
    have path := shifted.trans selected
    simpa only [ReduceTrans,ReduceTuple,putSuffix,putSelect,toEList,List.map_append,List.map_cons,List.map_nil,
      const32,List.cons_append,List.nil_append,List.append_assoc] using path
  exact combined.trans (put_finish_execution s f registers byte)

/-- Full actual put body, using the proved native character call and unchanged local registers. -/
theorem put_body_correct (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (registers byte : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (savedRegisters : f.locs[0]? = some (.int32 registers))
    (savedByte : f.locs[1]? = some (.int32 byte)) (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes byte).length ≤ 262144)
    (eventRoom : w.events.length+(characterBytes byte).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList IoBody.put,w⟩
      ⟨s,f,[const32 (putWord registers byte)],characterWorld w byte⟩ := by
  let rest := toEList putSuffix
  have read : ReduceTuple (s,f,toEList IoBody.put)
      (s,f,[const32 byte,.basic (.call 24)] ++ rest) := by
    rw [put_body_exact]
    exact reduce_append (Reduce.getLocal savedByte) ([.basic (.call 24)] ++ rest)
  obtain ⟨charActs,charRun⟩ := emit_character_correct env.toOutputRuntime b s f w byte
    instanceEq funcs noMutations outputRoom eventRoom
  have start : BrowserRun b [.internal] ⟨s,f,toEList IoBody.put,w⟩
      ⟨s,f,[const32 byte,.basic (.call 24)] ++ rest,w⟩ := .tail (.refl _) (.internal read)
  have emitted := browser_run_trans start (browser_run_append charRun rest)
  obtain ⟨suffixActs,suffixRun,_⟩ := browser_run_of_reduceTrans
    (put_suffix_execution s f registers byte savedRegisters savedByte) b (characterWorld w byte)
  have finished := browser_run_trans emitted suffixRun
  exact ⟨_,by simpa only [appendBrowserConfig,List.nil_append,rest] using finished⟩

/-- Complete native function32 invocation/body/caller return, with exact output and packed result. -/
theorem put_correct (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (registers byte : I32)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes byte).length ≤ 262144)
    (eventRoom : w.events.length+(characterBytes byte).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨s,caller,[const32 (putWord registers byte)],characterWorld w byte⟩ := by
  let entry : Frame := {inst := env.inst,locs := [.int32 registers,.int32 byte]}
  obtain ⟨acts,body⟩ := put_body_correct env b s entry w registers byte rfl funcs
    (by simp [entry]) (by simp [entry]) noMutations outputRoom eventRoom
  have called := browser_call_native_execution b s s w (characterWorld w byte) caller entry env.inst 32
    env.putAddress [.i32,.i32] [.i32] [] IoBody.put [.int32 registers,.int32 byte] [.int32 (putWord registers byte)] acts
    (by rw [instanceEq]; exact env.putBinding) (by rw [funcs]; exact env.putClosure) rfl rfl body
  exact ⟨_,by simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.put_body_exact
#print axioms SectorLisp.WasmBridge.shr16_step
#print axioms SectorLisp.WasmBridge.shl16_step
#print axioms SectorLisp.WasmBridge.or_step
#print axioms SectorLisp.WasmBridge.put_shift_execution
#print axioms SectorLisp.WasmBridge.put_finish_execution
#print axioms SectorLisp.WasmBridge.put_suffix_execution
#print axioms SectorLisp.WasmBridge.put_body_correct
#print axioms SectorLisp.WasmBridge.put_correct
