import SlispCompiler.Correctness.FullImageScratchExecutionFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Exact six-byte INT save, with real IRET restoration and original resources.
Aided by Muse Spark and Codex. -/

/-- Actual INT/IRET without an intervening body has exactly six-byte scratch.
RAM retains the real writes; saved FLAGS, registers and segments are restored. -/
theorem fullImage_interrupt_iret_scratch_frame {before : State} {flagsImage : Word}
    (layout : InterruptLayout before) (vector : Byte) (length : Nat)
    (valid : FlagsImage before.flags flagsImage) :
    FullImageScratchFrame before (iretData (interruptData before vector length flagsImage)) 6 := by
  have returned := interrupt_iret_return layout vector length valid
  have segments : (iretData (interruptData before vector length flagsImage)).segments = before.segments := by
    funext segment
    by_cases code : segment = .cs
    · subst segment; exact returned.2.1
    · exact returned.2.2.2.2.2 segment code
  refine ⟨returned.2.2.2.2.1 .cx (by decide), returned.2.2.2.2.1 .bp (by decide),
    returned.2.2.1, returned.2.2.2.2.1 .bx (by decide), segments,
    congrArg Flags.direction returned.2.2.2.1, ?_⟩
  intro point outside
  have bytes := interrupt_byte_frame layout vector length flagsImage (p := point)
  exact bytes (by
    rcases outside with left | right
    · exact Or.inl (by have lower := layout.lower; omega)
    · exact Or.inr right)

/-- Six bytes, rather than twelve, suffice for the declared IRET-only echo.
The full original execution reserve and all representations are retained. -/
theorem fullImage_interrupt_iret_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat} {flagsImage : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 6 ≤ reserve) (vector : Byte) (length : Nat) (valid : FlagsImage before.flags flagsImage) :
    FullImageExecutionPre image semantic (iretData (interruptData before vector length flagsImage)) limit reserve := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  exact fullImage_scratch_execution_frame compiled pre covered
    (fullImage_interrupt_iret_scratch_frame layout vector length valid)

private theorem architecture_zero_eq {before out : State}
    (zero : ArchitectureCore.Steps 0 before out) : out = before := by
  cases zero; rfl

/-- Transport applies at the actual zero-body witness endpoint, not a
canonical RAM replacement. -/
theorem fullImage_teletype_zero_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 6 ≤ reserve) (witness : TeletypeFirmwareWitness before world) (count : witness.firmwareCount = 0) :
    FullImageExecutionPre image semantic (iretData witness.exited) limit reserve := by
  have zero : ArchitectureCore.Steps 0 (interruptData before 16 2 witness.image) witness.exited := by
    rw [← count]; exact witness.firmware
  rw [architecture_zero_eq zero]
  exact fullImage_interrupt_iret_common compiled pre covered 16 2 witness.valid

/-- Initial stub bytes construct the echo witness AND its full resource
postcondition at the same real return, charging the original reserve only6. -/
theorem fullImage_teletype_stub_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (world : BiosWorld) (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 6 ≤ reserve)
    (loaded : FullImageTeletypeStubLoaded before) (function : readByteReg before .ah = 14) :
    ∃ witness : TeletypeFirmwareWitness before world,
      witness.firmwareCount = 0 ∧ FullImageTeletypeFirmwareFrame image before witness.exited witness.image ∧
      FullImageExecutionPre image semantic (iretData witness.exited) limit reserve ∧
      FullImageTeletypeStubLoaded (iretData witness.exited) ∧ witness.request = teletypeRequest before ∧
      witness.after = {world with teletype := world.teletype++[witness.request]} := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  obtain ⟨witness, count, frame, stub, request, after⟩ := fullImage_teletype_stub_full_witness world loaded layout function
  exact ⟨witness, count, frame, fullImage_teletype_zero_common compiled pre covered witness count, stub, request, after⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_interrupt_iret_scratch_frame
#print axioms SlispCompiler.Correctness.fullImage_interrupt_iret_common
#print axioms SlispCompiler.Correctness.fullImage_teletype_zero_common
#print axioms SlispCompiler.Correctness.fullImage_teletype_stub_common
