import SectorLispWasm.AllocArithmetic
import SectorLispWasm.EnsureBody

namespace SectorLisp.WasmBridge
open Wasm

/-- The exact unsigned page-rounding word computed by ensure. -/
def ensurePageWord (finish : I32) : I32 := Int.ishrU (finish+65535) 16

def ceilingPages (finish : Nat) : Nat := (finish+65535)/65536

theorem ensurePageWord_toNat (finish : I32) (nowrap : finish.toNat+65535 < 4294967296) :
    (ensurePageWord finish).toNat = ceilingPages finish.toNat := by
  simp only [ensurePageWord,Int.ishrU,BitVec.toNat_ushiftRight,BitVec.toNat_add]
  change ((finish.toNat+65535)%4294967296) >>> 16 = _
  rw [Nat.mod_eq_of_lt nowrap,Nat.shiftRight_eq_div_pow]
  rfl

theorem ceilingPages_covers (finish : Nat) : finish ≤ ceilingPages finish*pageSize := by
  unfold ceilingPages pageSize
  omega

theorem ceilingPages_fits (finish : I32) (nowrap : finish.toNat+65535 < 4294967296) :
    ceilingPages finish.toNat < 65536 := by
  unfold ceilingPages
  omega

/-- Execute the actual rounding and local assignment, not an assumed mathematical rounding. -/
theorem ensure_prefix_execution (s : StoreRecord) (f : Frame) (finish : I32)
    (lookup : f.locs[0]? = some (.int32 finish)) (locals : 1 < f.locs.length) :
    ReduceTrans (s,f,toEList EnsureBody.prefixCode)
      (s,setLocalFrame f 1 (.int32 (ensurePageWord finish)),[]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let shr : AdministrativeInstruction := .basic (.binop .i32 (.i (.shr .u)))
  let put : AdministrativeInstruction := .basic (.setLocal 1)
  have h1 : ReduceTuple (s,f,toEList EnsureBody.prefixCode)
      (s,f,[const32 finish,const32 65535,add,const32 16,shr,put]) := by
    simpa only [ReduceTuple,EnsureBody.prefixCode,toEList,List.map_cons,List.map_nil,const32,
      add,shr,put,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal lookup) [const32 65535,add,const32 16,shr,put]
  have h2 : ReduceTuple (s,f,[const32 finish,const32 65535,add,const32 16,shr,put])
      (s,f,[const32 (finish+65535),const32 16,shr,put]) := by
    simpa only [ReduceTuple,add,List.cons_append,List.nil_append] using
      reduce_append (add_step s f finish 65535) [const32 16,shr,put]
  have shift : Reduce s f [const32 (finish+65535),const32 16,shr]
      s f [const32 (ensurePageWord finish)] :=
    .simple (.binopSuccess rfl rfl rfl rfl)
  have h3 : ReduceTuple (s,f,[const32 (finish+65535),const32 16,shr,put])
      (s,f,[const32 (ensurePageWord finish),put]) := by
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append shift [put]
  have h4 : ReduceTuple (s,f,[const32 (ensurePageWord finish),put])
      (s,setLocalFrame f 1 (.int32 (ensurePageWord finish)),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensurePageWord_toNat
#print axioms SectorLisp.WasmBridge.ceilingPages_covers
#print axioms SectorLisp.WasmBridge.ceilingPages_fits
#print axioms SectorLisp.WasmBridge.ensure_prefix_execution
