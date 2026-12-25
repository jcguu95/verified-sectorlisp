import SlispCompiler.Correctness.FullImageBuiltinCompareBiosEvents

/- All actual branch choices follow the real AL byte, not a chosen flag.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_cmp_byte_zero (left right : Byte) (flags : Flags) :
    (SectorLisp.X86.byteAluFlags .cmp left right flags).zero=true ↔ left=right := by
  change ((left-right)==0)=true ↔ left=right
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have leftBound := left.isLt
    have rightBound := right.isLt
    simp only [BitVec.toNat_sub,show (0 : Byte).toNat=0 from by decide] at numeric
    omega
  · intro equal
    rw [equal]
    simp

theorem fullImage_cmp_byte_zero_bool (left right : Byte) (flags : Flags) :
    (SectorLisp.X86.byteAluFlags .cmp left right flags).zero=(left==right) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using fullImage_cmp_byte_zero left right flags

def FullImageBuiltinCompareSite.sourceTest (row : FullImageBuiltinCompareSite) (st : ArchitecturalState) : Bool :=
  match row with
  | .cdr => decide ((SectorLisp.X86.readByteReg st .al).toNat < row.immediate.toNat)
  | _ => SectorLisp.X86.readByteReg st .al == row.immediate

theorem fullImage_builtin_compare_source_decision (row : FullImageBuiltinCompareSite) (st : ArchitecturalState) :
    row.kind.taken (row.cmpArch st)=row.sourceTest st := by
  unfold FullImageBuiltinCompareSite.cmpArch
  rw [←fullImage_cmp_al_arch]
  unfold fullImageCmpAlArch
  rw [fullImage_cmp_byte_flags]
  cases row
  · exact fullImage_cmp_byte_zero_bool _ _ _
  · exact fullImage_cmp_byte_zero_bool _ _ _
  · exact fullImage_cmp_byte_zero_bool _ _ _
  · rfl

/-- The real four byte-comparison/branch pairs expose their actual AL decision
with the same event/CPU/BIOS execution and complete current-resource frame. -/
theorem fullCompile_builtin_compare_source_bios_events
    (row : FullImageBuiltinCompareSite)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 row.site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=row.arch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if row.sourceTest before.bus.machine.arch then row.target else BitVec.ofNat 16 (row.site+4)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,common,dataFinal,words,quietFinal⟩ :=
    fullCompile_builtin_compare_bios_events row world profiles haltProfile waitProfile compiled pre data entry platform quiet
  rw [fullImage_builtin_compare_source_decision] at ip
  exact ⟨final,events,run,cpu,core,bios,arch,ip,common,dataFinal,words,quietFinal⟩
end SlispCompiler.Correctness
