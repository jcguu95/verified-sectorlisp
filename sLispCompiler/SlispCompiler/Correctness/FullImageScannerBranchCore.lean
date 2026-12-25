import SlispCompiler.Correctness.FullImageScannerBranchEvents

/- Actual scanner branches, including JBE76, fetched events and same machine endpoint.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_scanner_branch_core_decode (displacement : Byte) (kind : FullImageScannerBranchKind) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([kind.opcode.toNat,displacement.toNat]++suffix)=some (.base (kind.coreInstruction displacement),2) := by
  cases kind <;> rfl

theorem fullImage_scanner_branch_returned_arch (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) :
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch=fullImageScannerBranchArch displacement kind before.bus.machine.arch := by
  change (Retirement.finishData (kind.decoded displacement).instruction before.bus.machine
    { (fullImageScannerBranchData queued site before).bus.machine with arch := fullImageScannerBranchArch displacement kind before.bus.machine.arch }
    .completed profiles.trapSampling).arch=fullImageScannerBranchArch displacement kind before.bus.machine.arch
  exact Retirement.finish_keeps_actual_arch _ _ _ _ _

theorem fullImage_scanner_branch_returned_core (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageScannerBranchBytes displacement kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_scanner_branch_returned_arch,fullImage_scanner_branch_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[kind.opcode.toNat,displacement.toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
  have decoded := fullImage_scanner_branch_core_decode displacement kind ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (kind.coreInstruction displacement),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_scanner_branch_returned_core
