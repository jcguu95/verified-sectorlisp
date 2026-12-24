import SectorLispWasm.InitializationFrames
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.AllocatedProfile
open Wasm ModuleInitialization
/-- Actual allocation uses identity function addresses: five hosts then32 natives. -/
theorem instance_functions : inst.funcs=List.range 37 := by rfl
theorem instance_globals : inst.globs=List.range 12 := by rfl
theorem instance_memory : inst.memory=[0] := by rfl
theorem instance_tables : inst.tab=[0] := by rfl
theorem instance_types : inst.types=ModuleFields.types := by rfl
/-- Uniform actual function binding, without an assumed closure index. -/
theorem function_binding (i : Nat) (h : i<37) : inst.funcs[i]?=some i := by
  rw [instance_functions]
  exact List.getElem?_range h
/-- Uniform actual global binding. -/
theorem global_binding (i : Nat) (h : i<12) : inst.globs[i]?=some i := by
  rw [instance_globals]
  exact List.getElem?_range h
/-- Every native closure is allocated from the SAME decoded module and instance. -/
theorem allocated_functions : allocated.funcs=hostStore.funcs++module.funcs.map
    (fun f=>FunctionClosure.funcNative inst
      (module.types.getD (match f.type with | .typeidx i=>i) (.tf [] [])) f.locals f.body) := by rfl
/-- The actual fresh memory has one page and the declared maximum2048. -/
theorem allocated_memory : allocated.mems=[memMk ⟨.i32,⟨1,some 2048⟩⟩] := by rfl
/-- The actual table is empty; no implicit compiled-expression entries exist. -/
theorem allocated_tables : allocated.tables=[{entries:=RunTable.uniform 0 none,maxOpt:=none}] := by rfl
/-- Every allocated global value is its evaluated initializer, in binary order. -/
theorem allocated_globals : allocated.globals.map Global.val=globalValues := by rfl
/-- Every allocated global retains its declaration's mutability. -/
theorem allocated_mutability : allocated.globals.map Global.mut_=module.globals.map (fun g=>g.type.mut_) := by rfl
/-- All data-initialized memories retain the actual declared type and one-page size. -/
theorem initialized_profiles {sEnd : StoreRecord}
    (h : initMems allocated inst (dataOffsets.map AddressOperand.unsigned) module.data=.ok sEnd) :
    sEnd.funcs=allocated.funcs ∧ sEnd.tables=allocated.tables ∧
    sEnd.globals.map Global.val=globalValues ∧
    sEnd.mems.map lengthMem=[65536] ∧ sEnd.mems.map Memory.type=[⟨.i32,⟨1,some 2048⟩⟩] := by
  obtain ⟨hf,ht,hg,hl,hmt⟩:=InitializationFrames.initMems_frame h
  refine ⟨hf,ht,?_,?_,?_⟩
  · rw [hg,allocated_globals]
  · rw [hl,allocated_memory];rfl
  · rw [hmt,allocated_memory];rfl
end SectorLisp.WasmBridge.AllocatedProfile
#print axioms SectorLisp.WasmBridge.AllocatedProfile.instance_functions
#print axioms SectorLisp.WasmBridge.AllocatedProfile.instance_globals
#print axioms SectorLisp.WasmBridge.AllocatedProfile.instance_memory
#print axioms SectorLisp.WasmBridge.AllocatedProfile.instance_tables
#print axioms SectorLisp.WasmBridge.AllocatedProfile.instance_types
#print axioms SectorLisp.WasmBridge.AllocatedProfile.function_binding
#print axioms SectorLisp.WasmBridge.AllocatedProfile.global_binding
#print axioms SectorLisp.WasmBridge.AllocatedProfile.allocated_functions
#print axioms SectorLisp.WasmBridge.AllocatedProfile.allocated_memory
#print axioms SectorLisp.WasmBridge.AllocatedProfile.allocated_tables
#print axioms SectorLisp.WasmBridge.AllocatedProfile.allocated_globals
#print axioms SectorLisp.WasmBridge.AllocatedProfile.allocated_mutability
#print axioms SectorLisp.WasmBridge.AllocatedProfile.initialized_profiles
