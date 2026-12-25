import SlispCompiler.Correctness.FullImageRel14BranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_rel14_branch_core_decode (kind : FullImageRel14BranchKind) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([kind.opcode.toNat,242]++suffix)=some (.base kind.coreInstruction,2) := by
  cases kind <;> rfl

theorem fullImage_rel14_branch_returned_arch (kind : FullImageRel14BranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) :
    (fullImageRel14BranchReturned kind queued profiles site before).bus.machine.arch=fullImageRel14BranchArch kind before.bus.machine.arch := by
  change (Retirement.finishData kind.decoded.instruction before.bus.machine
    { (fullImageRel14BranchData queued site before).bus.machine with arch := fullImageRel14BranchArch kind before.bus.machine.arch }
    .completed profiles.trapSampling).arch=fullImageRel14BranchArch kind before.bus.machine.arch
  exact Retirement.finish_keeps_actual_arch _ _ _ _ _

theorem fullImage_rel14_branch_returned_core (kind : FullImageRel14BranchKind) (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageRel14BranchBytes kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRel14BranchReturned kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_rel14_branch_returned_arch,fullImage_rel14_branch_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[kind.opcode.toNat,242] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_rel14_branch_core_decode kind ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base kind.coreInstruction,2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness
