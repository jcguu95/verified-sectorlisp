import SectorLispWasm.AllocArithmetic
import SectorLispWasm.Guards
import SectorLispWasm.Globals

namespace SectorLisp.WasmBridge
open Wasm

def allocSaveCount : List AdministrativeInstruction := toEList (AllocBody.body.drop 1 |>.take 2)
def allocLimitCheck : List AdministrativeInstruction := toEList (AllocBody.body.drop 3 |>.take 6)

theorem alloc_save_count_exact : allocSaveCount =
    [.basic (.getGlobal 1),.basic (.setLocal 2)] := by decide +kernel

theorem alloc_limit_check_exact : allocLimitCheck =
    [.basic (.getLocal 2),.basic (.getGlobal 5),.basic (.relop .i32 (.i (.lt .u))),
     const32 2,const32 0,.basic (.call 5)] := by decide +kernel

/-- Read the actual heap-count global and save it in the original local slot. -/
theorem alloc_save_count_execution (s : StoreRecord) (f : Frame) (next : Nat)
    (countIndex : Nat) (countGlobal : Global)
    (binding : f.inst.globs[1]? = some countIndex)
    (found : s.globals[countIndex]? = some countGlobal)
    (value : countGlobal.val = .int32 (BitVec.ofNat 32 next)) (locals : 2 < f.locs.length) :
    ReduceTrans (s,f,allocSaveCount)
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next)),[]) := by
  have h1 : ReduceTuple (s,f,allocSaveCount)
      (s,f,[const32 (BitVec.ofNat 32 next),.basic (.setLocal 2)]) := by
    rw [alloc_save_count_exact]
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 1 countIndex countGlobal binding found) [.basic (.setLocal 2)]
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 next),.basic (.setLocal 2)])
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next)),[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail .refl h1) h2

/-- The original unsigned heap-limit check executes require's proved success path. -/
theorem alloc_limit_check_execution (s : StoreRecord) (f : Frame) (next : Nat) (limit : I32)
    (limitIndex requireAddress : Nat) (limitGlobal : Global)
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 next)))
    (binding : f.inst.globs[5]? = some limitIndex)
    (found : s.globals[limitIndex]? = some limitGlobal) (value : limitGlobal.val = .int32 limit)
    (fits : next < 4294967296) (room : next < limit.toNat)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,allocLimitCheck) (s,f,[]) := by
  let idx := BitVec.ofNat 32 next
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let suffix := [const32 2,const32 0,.basic (.call 5)]
  have h1 : ReduceTuple (s,f,allocLimitCheck)
      (s,f,[const32 idx,.basic (.getGlobal 5),cmp] ++ suffix) := by
    rw [alloc_limit_check_exact]
    simpa only [ReduceTuple,idx,cmp,suffix,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) ([.basic (.getGlobal 5),cmp] ++ suffix)
  have h2 : ReduceTuple (s,f,[const32 idx,.basic (.getGlobal 5),cmp] ++ suffix)
      (s,f,[const32 idx,const32 limit,cmp] ++ suffix) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (global_read_step s f 5 limitIndex limitGlobal binding found) [const32 idx] ([cmp] ++ suffix) rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 idx) (.int32 limit) = true := by
    change decide (idx.toNat < limit.toNat) = true
    have n : idx.toNat = next := Nat.mod_eq_of_lt fits
    simp only [n,room,decide_true]
  have h3 : ReduceTuple (s,f,[const32 idx,const32 limit,cmp] ++ suffix)
      (s,f,[const32 1] ++ suffix) := by
    simpa [ReduceTuple,cmp,comparison,wasmBool,const32] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 idx) (v2 := .int32 limit)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)) suffix
  have call := require_call_execution s f f.inst requireAddress 1 2 0 requireBinding requireClosure (by decide)
  have check : ReduceTrans (s,f,allocLimitCheck) (s,f,[const32 1] ++ suffix) :=
    .tail (.tail (.tail .refl h1) h2) h3
  exact check.trans call

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_save_count_exact
#print axioms SectorLisp.WasmBridge.alloc_limit_check_exact
#print axioms SectorLisp.WasmBridge.alloc_save_count_execution
#print axioms SectorLisp.WasmBridge.alloc_limit_check_execution
