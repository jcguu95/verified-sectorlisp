import SectorLispWasm.HostFailure
import SectorLispWasm.Guards

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

private theorem label_path {s s' : StoreRecord} {f f' : Frame}
    {code code' : List AdministrativeInstruction}
    (path : ReduceTrans (s,f,code) (s',f',code')) (n : Nat) :
    ReduceTrans (s,f,[.label n [] code]) (s',f',[.label n [] code']) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[.label n [] u.2.2])
        (v.1,v.2.1,[.label n [] v.2.2]) := by
    intro u v path
    induction path with
    | refl => exact .refl
    | tail path step ih =>
      exact .tail ih (Reduce.label _ _ 1 (.rec_ [] n [] (.base [] []) []) step
        (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList]))
  exact lift path

/-- The actual decoded require body with zero condition reaches import4,
retaining its reason/detail and pending unreachable continuation. -/
theorem require_zero_body (s : StoreRecord) (f : Frame) (reason detail : I32)
    (zero : f.locs[0]?=some (.int32 0))
    (code : f.locs[1]?=some (.int32 reason)) (value : f.locs[2]?=some (.int32 detail))
    (address : Nat) (binding : f.inst.funcs[4]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    ReduceTrans (s,f,toEList GuardBody.requireBody)
      (s,f,[.label 0 [] [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
        [.int32 reason,.int32 detail],.basic .unreachable]]) := by
  let body : Wasm.Expr := [.getLocal 1,.getLocal 2,.call 4,.unreachable]
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) body [])
  have get : ReduceTuple (s,f,toEList GuardBody.requireBody)
      (s,f,[const32 0,.basic (.testop .i32 .eqz),branch]) := by
    simpa only [GuardBody.requireBody,toEList,List.map_cons,List.map_nil,branch,body,
      ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal zero) [.basic (.testop .i32 .eqz),branch]
  have test : ReduceTuple (s,f,[const32 0,.basic (.testop .i32 .eqz),branch])
      (s,f,[const32 1,branch]) := by
    have eqz : wasmBool (Int.ieqz (0 : I32))=1 := by decide +kernel
    simpa only [ReduceTuple,const32,eqz,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c := 0))) [branch]
  have choose : ReduceTuple (s,f,[const32 1,branch]) (s,f,[.basic (.block (.result none) body)]) :=
    .simple (.ifTrue (by decide))
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have reasonStep : ReduceTuple (s,f,toEList body)
      (s,f,[const32 reason,.basic (.getLocal 2),.basic (.call 4),.basic .unreachable]) := by
    simpa only [ReduceTuple,const32,body,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal code) [.basic (.getLocal 2),.basic (.call 4),.basic .unreachable]
  have detailStep : ReduceTuple (s,f,[const32 reason,.basic (.getLocal 2),.basic (.call 4),.basic .unreachable])
      (s,f,[const32 reason,const32 detail,.basic (.call 4),.basic .unreachable]) :=
    reduce_context (Reduce.getLocal value) [const32 reason] [.basic (.call 4),.basic .unreachable] rfl
  have host := reduceTrans_append (call_host_boundary s f 4 address 4 [.i32,.i32] []
    [.int32 reason,.int32 detail] binding closure rfl) [.basic .unreachable]
  have inside := ((.tail (.tail .refl reasonStep) detailStep : ReduceTrans (s,f,toEList body)
    (s,f,[const32 reason,const32 detail,.basic (.call 4),.basic .unreachable])).trans host)
  have before : ReduceTrans (s,f,toEList GuardBody.requireBody)
      (s,f,[.label 0 [] (toEList body)]) :=
    .tail (.tail (.tail (.tail .refl get) test) choose) enter
  exact before.trans (label_path inside 0)

/-- Full actual require5 invocation with zero condition reaches abort4. Its
pending host configuration has no normal continuation in any caller frame.
Bindings are concrete code/host closures, never a supplied future execution. -/
theorem require_zero_call_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (reason detail : I32) (requireAddress abortAddress : Nat)
    (binding : caller.inst.funcs[5]?=some requireAddress)
    (closure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 reason,const32 detail,.basic (.call 5)],world⟩ out ∧
      ∀ later final, BrowserRun b later out final → later=[] ∧ final=out := by
  let frame : Frame := ⟨[.int32 0,.int32 reason,.int32 detail],inst⟩
  let terminalCode : List AdministrativeInstruction :=
    [.local 0 frame [.label 0 [] [.label 0 []
      [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail],.basic .unreachable]]]]
  have call : ReduceTuple (s,caller,[const32 0,const32 reason,const32 detail,.basic (.call 5)])
      (s,caller,[const32 0,const32 reason,const32 detail,.invoke requireAddress]) :=
    reduce_context (Reduce.call binding) [const32 0,const32 reason,const32 detail] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 0,const32 reason,const32 detail,.invoke requireAddress])
      (s,caller,[.local 0 frame [.label 0 [] (toEList GuardBody.requireBody)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
      [.i32,.i32,.i32] [] [.int32 0,.int32 reason,.int32 detail] 3 0 [] inst
      closure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have body := require_zero_body s frame reason detail rfl rfl rfl abortAddress abortBinding abortClosure
  have before : ReduceTrans (s,caller,[const32 0,const32 reason,const32 detail,.basic (.call 5)])
      (s,caller,[.local 0 frame [.label 0 [] (toEList GuardBody.requireBody)]]) :=
    .tail (.tail .refl call) invoke
  have path : ReduceTrans (s,caller,[const32 0,const32 reason,const32 detail,.basic (.call 5)])
      (s,caller,terminalCode) :=
    before.trans (reduceTrans_native_context body caller 0)
  obtain ⟨actions,run,pure⟩ := browser_run_of_reduceTrans path b world
  refine ⟨actions,⟨s,caller,terminalCode,world⟩,run,?_⟩
  intro later final after
  let hole : Llholed := .local [] 0 frame (.label [] 0 []
    (.label [] 0 [] (.base [] [.basic .unreachable]) []) []) []
  have pending : toVal terminalCode=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail] hole) := by
    exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail] hole)
  exact browser_abort_terminal b s caller world terminalCode reason detail hole pending after

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.require_zero_body
#print axioms SectorLisp.WasmBridge.require_zero_call_terminal
