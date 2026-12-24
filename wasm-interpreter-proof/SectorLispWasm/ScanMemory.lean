import SectorLispWasm.ScanRepeat
import SectorLispWasm.CopyMemoryState

namespace SectorLisp.WasmBridge
open Wasm

/-- A single finite scratch budget for the entire recursive scan; no execution assumption. -/
structure ScanBounds where
  scratch : Nat
  maxToken : Nat
  maxPages : Nat
  addressBound : scratch+maxToken+1+65535<4294967296
  pageBound : ceilingPages (scratch+maxToken+1)≤maxPages
  pagesFit : maxPages<65536

/-- Whole-page memory and declared growth limits remain uniform across recursive scanner calls. -/
structure ScanMemory (bounds : ScanBounds) (m : Memory) : Prop where
  address : m.type.address=.i32
  pages : ∃ old, lengthMem m=old*pageSize ∧ old≤bounds.maxPages
  maximum : m.type.limits.max.all (bounds.maxPages≤·)=true

/-- The natural scratch end is exactly the actual i32 sum under the common budget. -/
theorem ScanBounds.end_nat (bounds : ScanBounds) (length : Nat) (fits : length≤bounds.maxToken) :
    (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1).toNat=bounds.scratch+length+1 := by
  have a : (BitVec.ofNat 32 bounds.scratch).toNat=bounds.scratch := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
  have n : (BitVec.ofNat 32 length).toNat=length := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
  have sum:=scan_append_address_bounds (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 length)
    (by rw [a,n]; have h:=bounds.addressBound; omega)
  rw [sum.2.1,a,n]

/-- Uniform budget and memory supply all concrete append capacity/rounding conditions. -/
noncomputable def ScanMemory.appendContext {bounds : ScanBounds} {env : ScanRuntime} {count fuel length : Nat}
    {steps cache pending : I32} {s : StoreRecord} {m : Memory} (memory : ScanMemory bounds m)
    (state : ScanRuntimeState env count fuel steps cache pending (BitVec.ofNat 32 bounds.scratch) s m)
    (f : Frame) (instEq : f.inst=env.inst) (fits : length≤bounds.maxToken) :
    ScanAppendContext s f m (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 length) := by
  let old := Classical.choose memory.pages
  have whole := (Classical.choose_spec memory.pages).1
  have oldBound := (Classical.choose_spec memory.pages).2
  have target : ceilingPages (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1).toNat≤bounds.maxPages := by
    rw [bounds.end_nat length fits]
    have h:=bounds.pageBound
    unfold ceilingPages at h ⊢
    omega
  have cap : max old (ceilingPages (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1).toNat)≤bounds.maxPages :=
    Nat.max_le.mpr ⟨oldBound,target⟩
  exact state.appendContext f instEq (BitVec.ofNat 32 length) old whole memory.address (by have h:=bounds.pagesFit; omega)
    (by have h:=bounds.addressBound; have a : (BitVec.ofNat 32 bounds.scratch).toNat≤bounds.scratch := Nat.mod_le _ _;
        have n : (BitVec.ofNat 32 length).toNat≤length := Nat.mod_le _ _; omega)
    (by rw [memory.address]; change _≤65536; have h:=bounds.pagesFit; omega)
    (by have maximum := memory.maximum
        cases h : m.type.limits.max with
        | none => rfl
        | some limit => simp only [h,Option.all_some,decide_eq_true_eq] at maximum ⊢
                        omega)

/-- Exact store8 result preserves the common whole-page type and future declared growth bounds. -/
theorem ScanMemory.afterAppend {bounds : ScanBounds} {m : Memory} (memory : ScanMemory bounds m)
    (length : Nat) (pending : I32) (fits : length≤bounds.maxToken) :
    ScanMemory bounds (scratchAppendMemory m (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 length) pending) := by
  obtain ⟨old,whole,oldBound⟩:=memory.pages
  have target : ceilingPages (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1).toNat≤bounds.maxPages := by
    rw [bounds.end_nat length fits]
    have h:=bounds.pageBound; unfold ceilingPages at h ⊢; omega
  obtain ⟨pages,whole1,bound1⟩:=ensuredMemory_pages m _ old bounds.maxPages whole oldBound target
  have fields:=ensuredMemory_type_fields m (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1)
  have finishNat:=bounds.end_nat length fits
  have start : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length).toNat=bounds.scratch+length := by
    have a : (BitVec.ofNat 32 bounds.scratch).toNat=bounds.scratch := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
    have n : (BitVec.ofNat 32 length).toNat=length := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
    have h:=scan_append_address_bounds (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 length)
      (by rw [a,n]; have h:=bounds.addressBound; omega)
    rw [h.1,a,n]
  have room : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length).toNat+1≤
      lengthMem (ensuredMemory m (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 length+1)) := by
    rw [start,←finishNat]; exact ensuredMemory_covers m _ old whole
  refine ⟨fields.1.trans memory.address,⟨pages,?_,bound1⟩,?_⟩
  · unfold scratchAppendMemory
    rw [byteMemory_length _ _ _ room]; exact whole1
  · change (ensuredMemory m _).type.limits.max.all (bounds.maxPages≤·)=true
    rw [fields.2]; exact memory.maximum

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanBounds.end_nat
#print axioms SectorLisp.WasmBridge.ScanMemory.appendContext
#print axioms SectorLisp.WasmBridge.ScanMemory.afterAppend
