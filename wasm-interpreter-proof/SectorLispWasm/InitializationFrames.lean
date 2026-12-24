import SectorLispWasm.DecodedModule
namespace SectorLisp.WasmBridge.InitializationFrames
open Wasm
/-- Data writes change only memory; all native closures, tables and globals survive. -/
theorem initMem_frame {s t : StoreRecord} {inst : Instance} {off : Nat} {d : ModuleData}
    (h : initMem s inst off d=.ok t) : t.funcs=s.funcs ∧ t.tables=s.tables ∧ t.globals=s.globals := by
  obtain ⟨i,mem,hi,hm,hb,ht⟩:=initMem_ok_iff.mp h
  subst t
  exact ⟨rfl,rfl,rfl⟩
/-- Every successful bounded data write preserves all memory lengths and types. -/
theorem initMem_memories {s t : StoreRecord} {inst : Instance} {off : Nat} {d : ModuleData}
    (h : initMem s inst off d=.ok t) : t.mems.map lengthMem=s.mems.map lengthMem ∧ t.mems.map Memory.type=s.mems.map Memory.type := by
  obtain ⟨i,mem,hi,hm,hb,ht⟩:=initMem_ok_iff.mp h
  subst t
  have hsize : lengthMem {mem with data:=mem.data.splice off d.init}=lengthMem mem := by
    change max (lengthMem mem) (min off (lengthMem mem)+d.init.length)=_
    rw [Nat.min_eq_left (by omega),Nat.max_eq_left hb]
  obtain ⟨bound,hget⟩:=List.getElem?_eq_some_iff.mp hm
  constructor
  · change (s.mems.set i {mem with data:=mem.data.splice off d.init}).map lengthMem=_
    rw [List.map_set,hsize]
    have he : (s.mems.map lengthMem)[i]'(by simpa using bound)=lengthMem mem := by simp [hget]
    rw [←he,List.set_getElem_self]
  · change (s.mems.set i {mem with data:=mem.data.splice off d.init}).map Memory.type=_
    rw [List.map_set]
    have he : (s.mems.map Memory.type)[i]'(by simpa using bound)=mem.type := by simp [hget]
    change (s.mems.map Memory.type).set i mem.type=_
    rw [←he,List.set_getElem_self]
/-- All data segments preserve the SAME closures, tables, globals, memory lengths/types. -/
theorem initMems_frame {s t : StoreRecord} {inst : Instance} {os : List Nat} {ds : List ModuleData}
    (h : initMems s inst os ds=.ok t) :
    t.funcs=s.funcs ∧ t.tables=s.tables ∧ t.globals=s.globals ∧
    t.mems.map lengthMem=s.mems.map lengthMem ∧ t.mems.map Memory.type=s.mems.map Memory.type := by
  induction os generalizing s t ds with
  | nil =>
    cases ds with
    | nil => simp only [initMems,Except.ok.injEq] at h;subst t;exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | cons d ds => simp [initMems] at h
  | cons off os ih =>
    cases ds with
    | nil => simp [initMems] at h
    | cons d ds =>
      obtain ⟨mid,first,rest⟩:=initMems_cons.mp h
      obtain ⟨hf,ht,hg⟩:=initMem_frame first
      obtain ⟨hl,hmt⟩:=initMem_memories first
      obtain ⟨hf2,ht2,hg2,hl2,hmt2⟩:=ih rest
      exact ⟨hf2.trans hf,ht2.trans ht,hg2.trans hg,hl2.trans hl,hmt2.trans hmt⟩
/-- There exists the actual data-initialized store, retaining all allocated profiles. -/
theorem initialized_exists : ∃ sEnd : StoreRecord,
    initMems ModuleInitialization.allocated ModuleInitialization.inst
      (ModuleInitialization.dataOffsets.map AddressOperand.unsigned) ModuleInitialization.module.data=.ok sEnd ∧
    sEnd.funcs=ModuleInitialization.allocated.funcs ∧
    sEnd.tables=ModuleInitialization.allocated.tables ∧
    sEnd.globals=ModuleInitialization.allocated.globals ∧
    sEnd.mems.map lengthMem=ModuleInitialization.allocated.mems.map lengthMem ∧
    sEnd.mems.map Memory.type=ModuleInitialization.allocated.mems.map Memory.type := by
  obtain ⟨sEnd,h⟩:=initMems_exists_of_bounds ModuleInitialization.data_bounds
  exact ⟨sEnd,h,initMems_frame h⟩
end SectorLisp.WasmBridge.InitializationFrames
#print axioms SectorLisp.WasmBridge.InitializationFrames.initMem_frame
#print axioms SectorLisp.WasmBridge.InitializationFrames.initMem_memories
#print axioms SectorLisp.WasmBridge.InitializationFrames.initMems_frame
#print axioms SectorLisp.WasmBridge.InitializationFrames.initialized_exists
