import SectorLispWasm.IoBody
import SectorLispWasm.HostImports

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete output closures and import bindings; no body execution is assumed. -/
structure OutputRuntime where
  inst : Instance
  funcs : List FunctionClosure
  writeAddress : Nat
  eventAddress : Nat
  hitAddress : Nat
  emitByteAddress : Nat
  emitCharacterAddress : Nat
  writeBinding : inst.funcs[1]? = some writeAddress
  eventBinding : inst.funcs[2]? = some eventAddress
  hitBinding : inst.funcs[3]? = some hitAddress
  emitByteBinding : inst.funcs[23]? = some emitByteAddress
  emitCharacterBinding : inst.funcs[24]? = some emitCharacterAddress
  writeClosure : funcs[writeAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 1))
  eventClosure : funcs[eventAddress]? = some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2))
  hitClosure : funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))
  emitByteClosure : funcs[emitByteAddress]? = some (.funcNative inst (.tf [.i32] []) [] IoBody.emitByte)
  emitCharacterClosure : funcs[emitCharacterAddress]? = some (.funcNative inst (.tf [.i32] []) [] IoBody.emitCharacter)

def emittedWorld (w : HostWorld) (byte : I32) : HostWorld :=
  {w with output := w.output ++ [byte], events := w.events ++ [.teletype byte 0 2]}
def hitWorld (w : HostWorld) (rule : I32) : HostWorld :=
  {w with rules := if rule ∈ w.rules then w.rules else rule::w.rules}
def characterBytes (byte : I32) : List I32 := if byte = 13 then [byte,10] else [byte]
def characterWorld (w : HostWorld) (byte : I32) : HostWorld :=
  let h := hitWorld w (if byte = 13 then 38 else 39)
  {h with
    output := h.output ++ characterBytes byte
    events := h.events ++ (characterBytes byte).map (fun x => HostEvent.teletype x 0 2)}

/-- Host-aware body execution also preserves the actual void block and its normal exit. -/
theorem browser_void_block {b : HostBindings} {s s' : StoreRecord} {f f' : Frame}
    {w w' : HostWorld} {acts : List BrowserAction} {body : Wasm.Expr}
    (run : BrowserRun b acts ⟨s,f,toEList body,w⟩ ⟨s',f',[],w'⟩) :
    BrowserRun b ([.internal] ++ acts ++ [.internal])
      ⟨s,f,[.basic (.block (.result none) body)],w⟩ ⟨s',f',[],w'⟩ := by
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have first : BrowserRun b [.internal] ⟨s,f,[.basic (.block (.result none) body)],w⟩
      ⟨s,f,[.label 0 [] (toEList body)],w⟩ := .tail (.refl _) (.internal enter)
  have nested := browser_run_label run 0 []
  have leave : ReduceTuple (s',f',[.label 0 [] []]) (s',f',[]) := .simple (.labelConst rfl)
  simpa only [List.append_assoc,List.singleton_append] using
    BrowserRun.tail (browser_run_trans first nested) (.internal leave)

/-- Actual local read/equality/if instructions select the original void branch. -/
theorem local_eq_if (s : StoreRecord) (f : Frame) (j : Nat) (x k : I32) (yes no : Wasm.Expr)
    (saved : f.locs[j]? = some (.int32 x)) :
    ReduceTrans (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i .eq),.if_ (.result none) yes no])
      (s,f,[.basic (.block (.result none) (if x=k then yes else no))]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i .eq))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) yes no)
  have read : ReduceTuple
      (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i .eq),.if_ (.result none) yes no])
      (s,f,[const32 x,const32 k,cmp,branch]) := by
    simpa only [ReduceTuple,toEList,List.map_cons,List.map_nil,cmp,branch,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [const32 k,cmp,branch]
  have equal : appRelop (.i .eq) (.int32 x) (.int32 k) = decide (x=k) := by
    by_cases same : x=k
    · subst k; simp [appRelop,appRelopI,Int.ieq]
    · simp [appRelop,appRelopI,Int.ieq,same]
  have compare : ReduceTuple (s,f,[const32 x,const32 k,cmp,branch])
      (s,f,[const32 (wasmBool (decide (x=k))),branch]) := by
    simpa only [ReduceTuple,cmp,equal,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 x) (v2 := .int32 k)
        (t := .i32) (op := .i .eq) rfl rfl rfl)) [branch]
  have choose : ReduceTuple (s,f,[const32 (wasmBool (decide (x=k))),branch])
      (s,f,[.basic (.block (.result none) (if x=k then yes else no))]) := by
    by_cases same : x=k
    · simpa [ReduceTuple,same,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifTrue (n := (1 : I32))
          (tf := .result none) (e1s := yes) (e2s := no) (by decide)))
    · simpa [ReduceTuple,same,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifFalse (n := (0 : I32)) (tf := .result none) (e1s := yes) (e2s := no) rfl))
  exact .tail (.tail (.tail .refl read) compare) choose

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_void_block
#print axioms SectorLisp.WasmBridge.local_eq_if
