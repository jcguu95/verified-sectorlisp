/- Native JNE proof interface extension. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeScanBranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_native_scan_branch_core_decode (kind : FullImageNativeScanBranchKind) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([kind.opcode.toNat,3]++suffix)=some (.base kind.coreInstruction,2) := by
  cases kind <;> rfl

theorem fullImage_native_scan_branch_returned_arch (kind : FullImageNativeScanBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeScanBranchReturned kind queued profiles site before).bus.machine.arch=fullImageNativeScanBranchArch kind before.bus.machine.arch := by
  change (Retirement.finishData kind.decoded.instruction before.bus.machine
    { (fullImageNativeScanBranchData queued site before).bus.machine with arch := fullImageNativeScanBranchArch kind before.bus.machine.arch }
    .completed profiles.trapSampling).arch=fullImageNativeScanBranchArch kind before.bus.machine.arch
  exact Retirement.finish_keeps_actual_arch _ _ _ _ _

theorem fullImage_native_scan_branch_returned_core (kind : FullImageNativeScanBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageNativeScanBranchBytes kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeScanBranchReturned kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_native_scan_branch_returned_arch,fullImage_native_scan_branch_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[kind.opcode.toNat,3] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_native_scan_branch_core_decode kind ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base kind.coreInstruction,2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_scan_branch_returned_core
