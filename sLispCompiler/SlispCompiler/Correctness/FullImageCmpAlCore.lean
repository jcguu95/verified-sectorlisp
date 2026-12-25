import SlispCompiler.Correctness.FullImageCmpAlEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual byte-immediate CMP AL with six defined status flags and no register write.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_cmp_al_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) :
    (fullImageCmpAlReturned queued profiles site immediate before).bus.machine.arch=fullImageCmpAlArch immediate before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageCmpAlReturned,fullImageCmpAlRetired,fullImageCmpAlData,fullImageCmpAlConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_cmp_al_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) (bytes : FullImageCmpAlBytes immediate before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageCmpAlReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_cmp_al_returned_arch,fullImage_cmp_al_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x3c,immediate.toNat] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x3c,immediate.toNat]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (fullImageCmpAlInstruction immediate),2) := by
    change some ((.base (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 immediate.toNat)))))) : SectorLisp.X86.ArchitectureCore.Instruction),2)=_
    rw [BitVec.ofNat_toNat]
    rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (fullImageCmpAlInstruction immediate),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness
