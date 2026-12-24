import SectorLispWasm.OutputRefinement
import SectorLispWasm.Control

namespace SectorLisp.WasmBridge
open Wasm

/-- Original local/equality/if selection, including a typed result block. -/
theorem local_eq_if_typed (s : StoreRecord) (f : Frame) (j : Nat) (x k : I32) (tf : BlockType) (yes no : Wasm.Expr)
    (saved : f.locs[j]? = some (.int32 x)) :
    ReduceTrans (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i .eq),.if_ tf yes no])
      (s,f,[.basic (.block tf (if x=k then yes else no))]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i .eq))
  let branch : AdministrativeInstruction := .basic (.if_ tf yes no)
  have read : ReduceTuple
      (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i .eq),.if_ tf yes no])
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
      (s,f,[.basic (.block tf (if x=k then yes else no))]) := by
    by_cases same : x=k
    · simpa [ReduceTuple,same,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifTrue (n := (1 : I32))
          (tf := tf) (e1s := yes) (e2s := no) (by decide)))
    · simpa [ReduceTuple,same,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifFalse (n := (0 : I32)) (tf := tf) (e1s := yes) (e2s := no) rfl))
  exact .tail (.tail (.tail .refl read) compare) choose


/-- A real no-argument result block executes its body and retains the returned value. -/
theorem value_block_execution {s s' : StoreRecord} {f f' : Frame} {body : Wasm.Expr}
    {value : Wasm.Value}
    (exec : ReduceTrans (s,f,toEList body) (s',f',[.basic (.const value)])) :
    ReduceTrans (s,f,[.basic (.block (.result (some .i32)) body)])
      (s',f',[.basic (.const value)]) := by
  have enter : ReduceTuple (s,f,[.basic (.block (.result (some .i32)) body)])
      (s,f,[.label 1 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := [.i32]) (vs := []) rfl rfl rfl
  have first : ReduceTrans (s,f,[.basic (.block (.result (some .i32)) body)])
      (s,f,[.label 1 [] (toEList body)]) := .tail .refl enter
  have leave : ReduceTuple (s',f',[.label 1 [] [.basic (.const value)]])
      (s',f',[.basic (.const value)]) := .simple (.labelConst rfl)
  exact (first.trans (reduceTrans_label_context exec 1)).tail leave

/-- Lift an actual finite execution through an unchanged constant stack prefix. -/
theorem reduceTrans_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (run : ReduceTrans (s,f,es) (s',f',es'))
    (pre rest : List AdministrativeInstruction) (constant : constList pre = true) :
    ReduceTrans (s,f,pre ++ es ++ rest) (s',f',pre ++ es' ++ rest) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,pre ++ u.2.2 ++ rest)
        (v.1,v.2.1,pre ++ v.2.2 ++ rest) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | @tail u v path step ih => exact .tail ih (reduce_context step pre rest constant)
  exact lift run

def normalizedCharacter (byte : I32) : I32 := if byte=13 then 10 else byte

/-- Execute the original typed CR branch, rather than replacing it by a host calculation. -/
theorem put_character_selection (s : StoreRecord) (f : Frame) (byte : I32)
    (saved : f.locs[1]? = some (.int32 byte)) :
    ReduceTrans (s,f,toEList [.getLocal 1,.const (.int32 13),.relop .i32 (.i .eq),
      .if_ (.result (some .i32)) [.const (.int32 10)] [.getLocal 1]])
      (s,f,[const32 (normalizedCharacter byte)]) := by
  have selected := local_eq_if_typed s f 1 byte 13 (.result (some .i32))
    [.const (.int32 10)] [.getLocal 1] saved
  have branch : ReduceTrans
      (s,f,toEList (if byte=13 then [.const (.int32 10)] else [.getLocal 1]))
      (s,f,[const32 (normalizedCharacter byte)]) := by
    by_cases cr : byte=13
    · simpa only [cr,ite_true,toEList,List.map_cons,List.map_nil,normalizedCharacter,const32] using
        (show ReduceTrans (s,f,[const32 10]) (s,f,[const32 10]) from .refl)
    · have read : ReduceTrans (s,f,[.basic (.getLocal 1)]) (s,f,[const32 byte]) :=
        .tail .refl (Reduce.getLocal saved)
      simpa only [cr,ite_false,toEList,List.map_cons,List.map_nil,normalizedCharacter,const32] using read
  exact selected.trans (value_block_execution branch)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.local_eq_if_typed
#print axioms SectorLisp.WasmBridge.value_block_execution
#print axioms SectorLisp.WasmBridge.reduceTrans_context
#print axioms SectorLisp.WasmBridge.put_character_selection
