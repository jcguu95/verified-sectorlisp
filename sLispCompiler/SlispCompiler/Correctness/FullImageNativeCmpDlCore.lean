import SlispCompiler.Correctness.FullImageNativeCmpDlEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual three-byte RAM fetch agrees with architecture decoding.
aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_cmp_dl_core_decode (immediate : Byte) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0x80,250,immediate.toNat]++suffix)=
      some (.base (.aluByte .cmp (.reg .dl) (.immediate immediate)),3) := by
  change some (SectorLisp.X86.ArchitectureCore.Instruction.base (SectorLisp.X86.RuntimeCore.Instruction.aluByte .cmp (.reg .dl) (.immediate (BitVec.ofNat 8 immediate.toNat))), 3) = _
  rw [BitVec.ofNat_toNat]
  rfl

theorem fullImage_native_cmp_dl_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) :
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch=fullImageNativeCmpDlArch immediate before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCmpDlReturned,fullImageNativeCmpDlRetired,fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_native_cmp_dl_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) (bytes : FullImageNativeCmpDlBytes before.bus.machine site immediate)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_native_cmp_dl_returned_arch,fullImage_native_cmp_dl_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0x80,250,immediate.toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_cmp_dl_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (.aluByte .cmp (.reg .dl) (.immediate immediate)),3,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_cmp_dl_returned_core
