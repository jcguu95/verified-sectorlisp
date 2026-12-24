import SectorLispWasm.CopyCall
import SectorLispWasm.AllocArithmetic

namespace SectorLisp.WasmBridge
open Wasm

def copyIndex (p : I32) : I32 := (p-32768) >>> (2 : Nat)

/-- Actual unsigned shift in the original pointer-to-index instruction sequence. -/
theorem copy_index_shift (s : StoreRecord) (f : Frame) (p : I32) :
    Reduce s f [const32 (p-32768),const32 2,.basic (.binop .i32 (.i (.shr .u)))]
      s f [const32 (copyIndex p)] := by
  exact .simple (.binopSuccess rfl rfl rfl rfl)

/-- Complete original index calculation and local assignment, with no assumed arithmetic result. -/
theorem copy_index_execution (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[2]? = some (.int32 p)) (locals : 3 < f.locs.length) :
    ReduceTrans (s,f,toEList CopyBody.indexCode)
      (s,setLocalFrame f 3 (.int32 (copyIndex p)),[]) := by
  let sub : AdministrativeInstruction := .basic (.binop .i32 (.i .sub))
  let shr : AdministrativeInstruction := .basic (.binop .i32 (.i (.shr .u)))
  let put : AdministrativeInstruction := .basic (.setLocal 3)
  have h1 : ReduceTuple (s,f,toEList CopyBody.indexCode)
      (s,f,[const32 p,const32 32768,sub,const32 2,shr,put]) := by
    simpa only [ReduceTuple,CopyBody.indexCode,toEList,List.map_cons,List.map_nil,sub,shr,put,
      const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [const32 32768,sub,const32 2,shr,put]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,sub,const32 2,shr,put])
      (s,f,[const32 (p-32768),const32 2,shr,put]) := by
    simpa only [ReduceTuple,sub,List.cons_append,List.nil_append] using
      reduce_append (sub_step s f p 32768) [const32 2,shr,put]
  have h3 : ReduceTuple (s,f,[const32 (p-32768),const32 2,shr,put])
      (s,f,[const32 (copyIndex p),put]) := by
    simpa only [ReduceTuple,shr,List.cons_append,List.nil_append] using
      reduce_append (copy_index_shift s f p) [put]
  have h4 : ReduceTuple (s,f,[const32 (copyIndex p),put])
      (s,setLocalFrame f 3 (.int32 (copyIndex p)),[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

/-- Non-atoms execute the real false branch and leave an empty instruction list. -/
theorem copy_atom_false (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[2]? = some (.int32 p)) (cell : 32768 ≤ p.toNat) :
    ReduceTrans (s,f,toEList CopyBody.atomCheck) (s,f,[]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) CopyBody.atomBranch [])
  have h1 : ReduceTuple (s,f,toEList CopyBody.atomCheck)
      (s,f,[const32 p,const32 32768,cmp,branch]) := by
    simpa only [ReduceTuple,CopyBody.atomCheck,toEList,List.map_cons,List.map_nil,cmp,branch,const32,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = false := by
    change decide (p.toNat < 32768) = false
    simp only [show ¬p.toNat < 32768 by omega,decide_false]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 0,branch]) := by
    have red : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    have zero : wasmBool false = (0 : I32) := by decide +kernel
    rw [comparison,zero] at red
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append red [branch]
  have h3 : ReduceTuple (s,f,[const32 0,branch])
      (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have empty : ReduceTrans (s,f,[.basic (.block (.result none) [])]) (s,f,[]) :=
    void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  have prepared : ReduceTrans (s,f,toEList CopyBody.atomCheck)
      (s,f,[.basic (.block (.result none) [])]) := .tail (.tail (.tail .refl h1) h2) h3
  exact prepared.trans empty

/-- Original old-pointer test selects its exact early-return block. -/
theorem copy_old_check (s : StoreRecord) (f : Frame) (idx mark : I32)
    (saved : f.locs[3]? = some (.int32 idx)) (marker : f.locs[0]? = some (.int32 mark))
    (old : idx.toNat < mark.toNat) :
    ReduceTrans (s,f,toEList CopyBody.oldCheck)
      (s,f,[.basic (.block (.result none) CopyBody.oldBranch)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) CopyBody.oldBranch [])
  have h1 : ReduceTuple (s,f,toEList CopyBody.oldCheck)
      (s,f,[const32 idx,.basic (.getLocal 0),cmp,branch]) := by
    simpa only [ReduceTuple,CopyBody.oldCheck,toEList,List.map_cons,List.map_nil,cmp,branch,const32,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved) [.basic (.getLocal 0),cmp,branch]
  have h2 : ReduceTuple (s,f,[const32 idx,.basic (.getLocal 0),cmp,branch])
      (s,f,[const32 idx,const32 mark,cmp,branch]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal marker) [const32 idx] [cmp,branch] rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 idx) (.int32 mark) = true := by
    change decide (idx.toNat < mark.toNat) = true
    simp only [old,decide_true]
  have h3 : ReduceTuple (s,f,[const32 idx,const32 mark,cmp,branch]) (s,f,[const32 1,branch]) := by
    have red : Reduce s f [const32 idx,const32 mark,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 idx) (.int32 mark)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 idx) (v2 := .int32 mark)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    have one : wasmBool true = (1 : I32) := by decide +kernel
    rw [comparison,one] at red
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append red [branch]
  have h4 : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) CopyBody.oldBranch)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_index_shift
#print axioms SectorLisp.WasmBridge.copy_index_execution
#print axioms SectorLisp.WasmBridge.copy_atom_false
#print axioms SectorLisp.WasmBridge.copy_old_check
