import SlispCompiler.Correctness.FullImageCompilerInitialRecursiveInvariant
import SlispCompiler.Correctness.FullImageEvalEntryConstruction
import SlispCompiler.Correctness.FullImageCallPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Exact first mismatch between the real loader/native CALL and the internal
   recursive stack contract. Aided by Muse Spark and Codex. -/
theorem fullCompile_initial_stack_top {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : image.layout.stackTop=32768 := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok
    (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  rw [(compileImage_shape imageResult).1,layout]

theorem fullCompile_initial_stack_pointer {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : (loadBiosImage image).regs .sp=32768 := by
  rw [(loadBiosImage_registers image).2.2.2.1,fullCompile_initial_stack_top compiled]
  rfl

theorem fullCompile_native_entry_stack_pointer {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    (nativeEntryAfterCall image (loadBiosImage image)).regs .sp=32766 := by
  rw [(nativeEntryAfterCall_registers (image:=image) (machine:=loadBiosImage image)).2.2,
    fullCompile_initial_stack_pointer compiled]
  rfl

theorem fullCompile_initial_internal_room_impossible {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (limit reserve : Nat) : ¬RuntimeStackRoom semantic (loadBiosImage image) limit reserve := by
  intro room
  have upper := room.upper
  rw [fullCompile_initial_stack_pointer compiled] at upper
  change 32768+1<32768 at upper
  omega

theorem fullCompile_native_entry_internal_upper_impossible {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ¬((nativeEntryAfterCall image (loadBiosImage image)).regs .sp).toNat+3<32768 := by
  rw [fullCompile_native_entry_stack_pointer compiled]
  decide

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_initial_stack_top
#print axioms SlispCompiler.Correctness.fullCompile_initial_stack_pointer
#print axioms SlispCompiler.Correctness.fullCompile_native_entry_stack_pointer
#print axioms SlispCompiler.Correctness.fullCompile_initial_internal_room_impossible
#print axioms SlispCompiler.Correctness.fullCompile_native_entry_internal_upper_impossible
