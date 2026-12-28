import SectorLispWasm.Arithmetic
import SectorLispWasm.AllocBody
import SectorLispWasm.CollectBody
import IrisWasm.Helpers.IrisWasmDeterm

namespace SectorLisp.WasmBridge.UnsignedCountArithmetic
open Wasm IrisWasm

/-- The comparison used by the decoded alloc guard. -/
def guardWord (index limit : I32) : I32 :=
  wasmBool (appRelop (.i (.lt .u)) (.int32 index) (.int32 limit))

theorem guard_nonzero_iff (index limit : I32) :
    guardWord index limit ≠ 0 ↔ index.toNat < limit.toNat := by
  change (if decide (index.toNat < limit.toNat) then (1 : I32) else 0) ≠ 0 ↔ _
  by_cases room : index.toNat < limit.toNat <;> simp [room]

/-- An actual comparison step has this precise result, even with an arbitrary
passive tail. This is an operation theorem, not a require-return theorem. -/
theorem comparison_step (store out : StoreRecord) (frame after : Frame)
    (index limit : I32) (tail next : List AdministrativeInstruction)
    (actual : Reduce store frame
      ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u)))] ++ tail)
      out after next) :
    out=store ∧ after=frame ∧ next=const32 (guardWord index limit)::tail := by
  have known : Reduce store frame
      ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u)))] ++ tail)
      store frame (const32 (guardWord index limit)::tail) := by
    simpa only [guardWord,const32,List.cons_append,List.nil_append] using
      SectorLisp.WasmBridge.reduce_append
        (Reduce.simple (ReduceSimple.relop (v1:=.int32 index) (v2:=.int32 limit)
          (t:=.i32) (op:=.i (.lt .u)) rfl rfl rfl)) tail
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    exact ⟨equal.1.symm,equal.2.1.symm,equal.2.2.symm⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible

/-- A nonzero value produced by the actual unsigned comparison supplies room.
The nonzero premise remains explicit until require's history is established. -/
theorem comparison_nonzero (store out : StoreRecord) (frame after : Frame)
    (index limit ok : I32) (tail : List AdministrativeInstruction)
    (actual : Reduce store frame
      ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u)))] ++ tail)
      out after (const32 ok::tail)) (nonzero : ok≠0) :
    index.toNat < limit.toNat := by
  obtain ⟨_,_,result⟩ := comparison_step store out frame after index limit tail _ actual
  have same : ok=guardWord index limit := by simpa [const32] using congrArg List.head? result
  exact (guard_nonzero_iff index limit).mp (same ▸ nonzero)

/-- Room under any unsigned i32 limit prevents the increment from wrapping.
No constructor bound on heap_limit or initial_count is assumed. -/
theorem increment_nowrap (index limit : I32) (room : index.toNat < limit.toNat) :
    (index+1).toNat=index.toNat+1 ∧ index.toNat < (index+1).toNat := by
  have limitBound : limit.toNat < 4294967296 := limit.isLt
  have fits : index.toNat + (1 : I32).toNat < 2^32 := by
    change index.toNat+1 < 4294967296
    omega
  have value := BitVec.toNat_add_of_lt fits
  have exactValue : (index+1).toNat=index.toNat+1 := by simpa using value
  exact ⟨exactValue,by omega⟩

/-- Every actual alloc-shaped add step produces the nonwrapping successor
under the explicit guard condition; the following setGlobal remains passive. -/
theorem increment_step (store out : StoreRecord) (frame after : Frame)
    (index limit : I32) (tail next : List AdministrativeInstruction)
    (room : index.toNat < limit.toNat)
    (actual : Reduce store frame
      ([const32 index,const32 1,.basic (.binop .i32 (.i .add))] ++ tail)
      out after next) :
    out=store ∧ after=frame ∧ next=const32 (index+1)::tail ∧
      (index+1).toNat=index.toNat+1 ∧ index.toNat < (index+1).toNat := by
  have known : Reduce store frame
      ([const32 index,const32 1,.basic (.binop .i32 (.i .add))] ++ tail)
      store frame (const32 (index+1)::tail) := by
    simpa only [List.cons_append,List.nil_append] using
      SectorLisp.WasmBridge.reduce_append (add_step store frame index 1) tail
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    exact ⟨equal.1.symm,equal.2.1.symm,equal.2.2.symm,increment_nowrap index limit room⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible

/-- Conditional collect arithmetic: an ordered mark/base/newCount gives an
exact subtraction and a reset between mark and newCount. These order premises
must still be derived from execution; collect need not preserve heap_count. -/
theorem collect_nowrap (mark base newCount : I32)
    (markBase : mark.toNat ≤ base.toNat) (baseCount : base.toNat ≤ newCount.toNat) :
    (newCount-base).toNat=newCount.toNat-base.toNat ∧
    (mark+(newCount-base)).toNat=mark.toNat+(newCount.toNat-base.toNat) ∧
    mark.toNat ≤ (mark+(newCount-base)).toNat ∧
    (mark+(newCount-base)).toNat ≤ newCount.toNat := by
  have subtract : (newCount-base).toNat=newCount.toNat-base.toNat :=
    BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def] using baseCount)
  have countBound : newCount.toNat < 4294967296 := newCount.isLt
  have fits : mark.toNat+(newCount-base).toNat < 2^32 := by
    rw [subtract]
    change mark.toNat+(newCount.toNat-base.toNat) < 4294967296
    omega
  have addition := BitVec.toNat_add_of_lt fits
  rw [subtract] at addition
  exact ⟨subtract,addition,by omega,by omega⟩

/-- The actual subtraction used after copy returns has the exact natural
difference, conditional on the still-explicit copy-phase count order. -/
theorem collect_subtract_step (store out : StoreRecord) (frame after : Frame)
    (base newCount : I32) (tail next : List AdministrativeInstruction)
    (baseCount : base.toNat ≤ newCount.toNat)
    (actual : Reduce store frame
      ([const32 newCount,const32 base,.basic (.binop .i32 (.i .sub))] ++ tail)
      out after next) :
    out=store ∧ after=frame ∧ next=const32 (newCount-base)::tail ∧
      (newCount-base).toNat=newCount.toNat-base.toNat := by
  have known : Reduce store frame
      ([const32 newCount,const32 base,.basic (.binop .i32 (.i .sub))] ++ tail)
      store frame (const32 (newCount-base)::tail) := by
    simpa only [List.cons_append,List.nil_append] using
      SectorLisp.WasmBridge.reduce_append (sub_step store frame newCount base) tail
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    exact ⟨equal.1.symm,equal.2.1.symm,equal.2.2.symm,
      BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def] using baseCount)⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible

/-- The actual reset addition produces a count between mark and newCount.
Its following count write is passive; this does not assert an entire collect
execution or derive the active-mark order premises. -/
theorem collect_reset_step (store out : StoreRecord) (frame after : Frame)
    (mark base newCount : I32) (tail next : List AdministrativeInstruction)
    (markBase : mark.toNat ≤ base.toNat) (baseCount : base.toNat ≤ newCount.toNat)
    (actual : Reduce store frame
      ([const32 mark,const32 (newCount-base),.basic (.binop .i32 (.i .add))] ++ tail)
      out after next) :
    out=store ∧ after=frame ∧ next=const32 (mark+(newCount-base))::tail ∧
      (mark+(newCount-base)).toNat=mark.toNat+(newCount.toNat-base.toNat) ∧
      mark.toNat ≤ (mark+(newCount-base)).toNat ∧
      (mark+(newCount-base)).toNat ≤ newCount.toNat := by
  have known : Reduce store frame
      ([const32 mark,const32 (newCount-base),.basic (.binop .i32 (.i .add))] ++ tail)
      store frame (const32 (mark+(newCount-base))::tail) := by
    simpa only [List.cons_append,List.nil_append] using
      SectorLisp.WasmBridge.reduce_append (add_step store frame mark (newCount-base)) tail
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨_,value,lower,upper⟩ := collect_nowrap mark base newCount markBase baseCount
    exact ⟨equal.1.symm,equal.2.1.symm,equal.2.2.symm,value,lower,upper⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible

/-- Bind the increment opcode and following count write to the decoded alloc. -/
theorem alloc_increment_fragment : toEList (AllocBody.body.drop 25 |>.take 4)=
    [.basic (.getLocal 2),const32 1,.basic (.binop .i32 (.i .add)),.basic (.setGlobal 1)] := by
  decide +kernel

/-- Bind the conditional reset arithmetic to the decoded collector suffix. -/
theorem collect_reset_fragment : toEList CollectBody.suffix=
    [.basic (.getLocal 0),.basic (.getLocal 4),.basic (.binop .i32 (.i .add)),
     .basic (.setGlobal 1),.basic (.getLocal 3)] := by decide +kernel

end SectorLisp.WasmBridge.UnsignedCountArithmetic

#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.guard_nonzero_iff
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.comparison_step
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.comparison_nonzero
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.increment_nowrap
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.increment_step
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.collect_nowrap
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.collect_subtract_step
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.collect_reset_step
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.alloc_increment_fragment
#print axioms SectorLisp.WasmBridge.UnsignedCountArithmetic.collect_reset_fragment
