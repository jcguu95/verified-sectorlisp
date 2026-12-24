import SectorLispWasm.MoveIteration
import SectorLispWasm.Control

namespace SectorLisp.WasmBridge
open Wasm

def moveLoopInstruction : AdministrativeInstruction := .basic (.loop (.result none) CollectBody.moveBody)
def moveLoopLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [moveLoopInstruction] code

/-- Preserve the actual loop continuation while executing each inner instruction. -/
theorem reduceTrans_loop_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (run : ReduceTrans (s,f,es) (s',f',es')) :
    ReduceTrans (s,f,[moveLoopLabel es]) (s',f',[moveLoopLabel es']) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[moveLoopLabel u.2.2])
        (v.1,v.2.1,[moveLoopLabel v.2.2]) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | @tail u v huv step ih =>
      rcases u with ⟨su,fu,eu⟩
      rcases v with ⟨sv,fv,ev⟩
      have nested : ReduceTuple (su,fu,[moveLoopLabel eu]) (sv,fv,[moveLoopLabel ev]) :=
        Reduce.label eu ev 1 (.rec_ [] 0 [moveLoopInstruction] (.base [] []) []) step
          (by simp [moveLoopLabel,lfilled,lfill,constList]) (by simp [moveLoopLabel,lfilled,lfill,constList])
      exact .tail ih nested
  exact lift run

/-- A completed actual iteration branches to and reopens the same loop. -/
theorem move_loop_repeat {s s' : StoreRecord} {f f' : Frame}
    (body : ReduceTrans (s,f,toEList CollectBody.moveBody) (s',f',[.basic (.br 0)])) :
    ReduceTrans (s,f,[moveLoopLabel (toEList CollectBody.moveBody)])
      (s',f',[moveLoopLabel (toEList CollectBody.moveBody)]) := by
  have nested := reduceTrans_loop_context body
  have branch : ReduceTuple (s',f',[moveLoopLabel [.basic (.br 0)]]) (s',f',[moveLoopInstruction]) := by
    exact .simple (.br (vs := []) (n := 0) (es := [moveLoopInstruction]) 0 (.base [] []) rfl rfl
      (by simp [lfilled,lfill,constList]))
  have reopen : ReduceTuple (s',f',[moveLoopInstruction])
      (s',f',[moveLoopLabel (toEList CollectBody.moveBody)]) :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  exact (nested.tail branch).tail reopen

/-- The original end test exits both the actual loop label and its enclosing block. -/
theorem move_loop_finish (s : StoreRecord) (f : Frame) (count : Nat)
    (savedCursor : f.locs[5]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count))) :
    ReduceTrans (s,f,[.label 0 [] [moveLoopLabel (toEList CollectBody.moveBody)]]) (s,f,[]) := by
  let rest := toEList (CollectBody.fromCode ++ CollectBody.toCode ++ CollectBody.cellCode ++ CollectBody.advance)
  have finish : ReduceTrans (s,f,toEList CollectBody.moveBody) (s,f,[.basic (.br 1)] ++ rest) := by
    simpa only [rest,CollectBody.moveBody,toEList,List.map_append,List.append_assoc] using
      reduceTrans_append (move_test_finish s f count savedCursor savedCount) rest
  have nested := reduceTrans_label_context (reduceTrans_loop_context finish) 0
  have leave : ReduceTuple (s,f,[.label 0 [] [moveLoopLabel ([.basic (.br 1)] ++ rest)]]) (s,f,[]) := by
    exact .simple (.br (vs := []) (n := 0) (es := []) 1
      (.rec_ [] 0 [moveLoopInstruction] (.base [] rest) []) rfl rfl
      (by simp [moveLoopLabel,lfilled,lfill,constList]))
  exact nested.tail leave

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.reduceTrans_loop_context
#print axioms SectorLisp.WasmBridge.move_loop_repeat
#print axioms SectorLisp.WasmBridge.move_loop_finish
