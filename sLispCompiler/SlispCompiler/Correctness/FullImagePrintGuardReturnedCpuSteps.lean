import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImagePrintGuardCmpEvents
import SlispCompiler.Correctness.FullImagePrintGuardTailEvents
/- Actual PRINT guard CPU certificates with shared generic loaded-byte proofs.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_guard_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardBranchCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_cpu (nativePrintGuardLoaded_of_code baseBound (by simpa using four) code) cs entry


/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/

theorem fullCompile_print_guard_tail_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_cpu (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_cpu (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry


end SlispCompiler.Correctness
