import SlispCompiler.Correctness.FullImageNativeTestSiFrames
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

/- The actual TEST SI RuntimeCore and event endpoint.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_test_si_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageNativeTestSiBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeTestSiReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_native_test_si_returned_arch,fullImage_native_test_si_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x85,0xf6] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x85,0xf6]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageTestSiInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨auxiliary,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩



theorem fullImage_test_si_sign (auxiliary : Bool) (before : ArchitecturalState) :
    (SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestSiInstruction 2 before).flags.sign=
      decide (32768≤(before.regs .si).toNat) := by
  change decide (32768≤(before.regs .si &&& before.regs .si).toNat)=_
  rw [BitVec.and_self]

def nativePrintPointerIsCell : Ptr → Bool | .atom _ => false | .cell _ => true

theorem nativePrint_pointer_sign {next : Nat} {pointer : Ptr}
    (capacity : next<8192) (bound : SectorLisp.X86.PtrInHeap next pointer) :
    decide (32768≤(SectorLisp.X86.encodePtr pointer).toNat)=nativePrintPointerIsCell pointer := by
  cases pointer with
  | atom symbol =>
    change symbol<32768 at bound
    simp [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat,nativePrintPointerIsCell]
    omega
  | cell address =>
    change address<next at bound
    have encoded := SectorLisp.X86.encodeCell_toNat (by omega : address<8192)
    change decide (32768≤(SectorLisp.X86.encodeCell address).toNat)=true
    rw [encoded]
    simp

end SlispCompiler.Correctness
