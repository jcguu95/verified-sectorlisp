import SlispCompiler.Correctness.FullImageCmpAlFrames
import SlispCompiler.Correctness.FullImageEvalCellBranchCode

/- Byte CMP CPU projection from the actual decoded event endpoint.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_cmp_al_returned_cpu (immediate : Byte) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (bytes : FullImageCmpAlBytes immediate before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageCmpAlReturned queued profiles site immediate before).bus.machine.arch := by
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
  have ownDecode : SectorLisp.X86.ArchitectureCore.decode
      ([0x3c,immediate.toNat]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (fullImageCmpAlInstruction immediate),2) := by
    change some ((.base (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 immediate.toNat)))))) : SectorLisp.X86.ArchitectureCore.Instruction),2)=_
    rw [BitVec.ofNat_toNat]
    rfl
  rw [←fetched,List.take_append_drop] at ownDecode
  have cpuDecoded := fullImage_native_base_decode_cpu ownDecode
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

end SlispCompiler.Correctness
