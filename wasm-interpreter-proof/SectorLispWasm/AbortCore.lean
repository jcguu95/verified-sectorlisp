import SectorLispWasm.RequireFailure
import SectorLispWasm.HostContext

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- An actual Core path to abort4, with the store and caller unchanged and
exact reason/detail in the pending host value. This is a compositional proof
result, not an additional machine or a successful host reply. -/
def AbortPath (s : StoreRecord) (f : Frame) (code : List AdministrativeInstruction)
    (reason detail : I32) : Prop :=
  ∃ out hole, ReduceTrans (s,f,code) (s,f,out) ∧
    toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail] hole)

private theorem AbortPath.before {s : StoreRecord} {f : Frame}
    {code middle : List AdministrativeInstruction} {reason detail : I32}
    (before : ReduceTrans (s,f,code) (s,f,middle)) (abort : AbortPath s f middle reason detail) :
    AbortPath s f code reason detail := by
  obtain ⟨out,hole,path,pending⟩ := abort
  exact ⟨out,hole,before.trans path,pending⟩

/-- A suspended continuation cannot run past the real abort boundary. -/
theorem AbortPath.append {s : StoreRecord} {f : Frame}
    {code : List AdministrativeInstruction} {reason detail : I32}
    (abort : AbortPath s f code reason detail) (suffix : List AdministrativeInstruction) :
    AbortPath s f (code++suffix) reason detail := by
  obtain ⟨out,hole,path,pending⟩ := abort
  refine ⟨out++suffix,llhAppend hole suffix,reduceTrans_append path suffix,?_⟩
  have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail]] := (of_to_val _ _ pending).symm
  rw [source,←llfill_append_suffix]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail] (llhAppend hole suffix))

/-- Abort is retained inside the exact native label/local frame. -/
theorem AbortPath.native {s : StoreRecord} {f : Frame}
    {code : List AdministrativeInstruction} {reason detail : I32}
    (abort : AbortPath s f code reason detail) (caller : Frame) (n : Nat) :
    AbortPath s caller [.local n f [.label n [] code]] reason detail := by
  obtain ⟨out,hole,path,pending⟩ := abort
  refine ⟨[.local n f [.label n [] out]],.local [] n f (.label [] n [] hole []) [],
    reduceTrans_native_context path caller n,?_⟩
  have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail]] := (of_to_val _ _ pending).symm
  rw [source]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail]
    (.local [] n f (.label [] n [] hole []) []))

/-- Lift a constructed abort path through actual direct call/native invocation.
Concrete uses must establish the body path rather than supply a future run. -/
theorem call_native_abort_path (s : StoreRecord) (caller : Frame) (inst : Instance)
    (index address : Nat) (params results locals : List ValueType) (body : Wasm.Expr)
    (args : List Wasm.Value) (reason detail : I32)
    (lookup : caller.inst.funcs[index]?=some address)
    (closure : s.funcs[address]?=some (.funcNative inst (.tf params results) locals body))
    (arguments : args.length=params.length)
    (bodyPath : AbortPath s ⟨args++nZeros locals,inst⟩ (toEList body) reason detail) :
    AbortPath s caller (vToEList args++[.basic (.call index)]) reason detail := by
  let entry : Frame := ⟨args++nZeros locals,inst⟩
  have call : ReduceTuple (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,vToEList args++[.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call lookup) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args++[.invoke address])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf params results) locals body)
      params locals args args.length locals.length (nZeros locals) inst
      closure rfl rfl rfl rfl arguments.symm rfl rfl rfl rfl
  have before : ReduceTrans (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    .tail (.tail .refl call) invoke
  exact AbortPath.before before (AbortPath.native bodyPath caller results.length)

/-- Construct the actual require5 abort path solely from its zero argument and
native/import bindings, retaining arbitrary reason/detail and caller. -/
theorem require_zero_abort_path (s : StoreRecord) (caller : Frame) (inst : Instance)
    (reason detail : I32) (requireAddress abortAddress : Nat)
    (binding : caller.inst.funcs[5]?=some requireAddress)
    (closure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s caller [const32 0,const32 reason,const32 detail,.basic (.call 5)] reason detail := by
  let frame : Frame := ⟨[.int32 0,.int32 reason,.int32 detail],inst⟩
  have path := require_zero_body s frame reason detail rfl rfl rfl abortAddress abortBinding abortClosure
  have body : AbortPath s frame (toEList GuardBody.requireBody) reason detail :=
    ⟨_,.label [] 0 [] (.base [] [.basic .unreachable]) [],path,to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail] (.label [] 0 [] (.base [] [.basic .unreachable]) []))⟩
  simpa only [vToEList,List.map_cons,List.map_nil,nZeros,List.append_nil,const32,List.cons_append,
    List.nil_append,frame] using call_native_abort_path s caller inst 5 requireAddress
      [.i32,.i32,.i32] [] [] GuardBody.requireBody [.int32 0,.int32 reason,.int32 detail]
      reason detail binding closure rfl body

/-- Every constructed abort path reaches a real BrowserRun terminal state,
with the complete store, caller and host world retained. -/
theorem AbortPath.browser_terminal {s : StoreRecord} {f : Frame}
    {code : List AdministrativeInstruction} {reason detail : I32}
    (abort : AbortPath s f code reason detail) (b : HostBindings) (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,f,code,world⟩ ⟨s,f,out,world⟩ ∧
      ∀ later final, BrowserRun b later ⟨s,f,out,world⟩ final →
        later=[] ∧ final=⟨s,f,out,world⟩ := by
  obtain ⟨out,hole,path,pending⟩ := abort
  obtain ⟨actions,run,pure⟩ := browser_run_of_reduceTrans path b world
  exact ⟨actions,out,run,fun later final run => browser_abort_terminal b s f world out
    reason detail hole pending run⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.AbortPath.append
#print axioms SectorLisp.WasmBridge.AbortPath.native
#print axioms SectorLisp.WasmBridge.call_native_abort_path
#print axioms SectorLisp.WasmBridge.require_zero_abort_path
#print axioms SectorLisp.WasmBridge.AbortPath.browser_terminal
