import SlispCompiler.Correctness.FullImageGcGuardTailContinuation
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageGcPatchEventBridge
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_gc_guard_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeGcStackGuardCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_cpu (nativeGcGuardLoaded_of_code baseBound four code) cs entry

theorem fullCompile_gc_guard_tail_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeGcStackGuardCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  cases kind with
  | branch =>
      have six := congrArg (List.take 6) bytes
      simp only [List.take_take] at six
      exact nativeCons_label6_guardBranch_cpu (nativeConsGuardBranchLoaded_of_code baseBound six code) cs entry
  | skip =>
      have skip := congrArg (fun bytes => (bytes.drop 6).take 3) bytes
      simp only [List.drop_take,List.take_take,List.drop_drop] at skip
      exact nativeCons_guardSkip_cpu (nativeConsGuardSkipLoaded_of_code baseBound skip code) cs entry

theorem fullCompile_gc_patch_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = 304) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcPatchReturned profiles target before).bus.machine.arch := by
  have reference := fullImageCons_selectedPatch_cpu
    (offset := 304) (length := 4) (label := 7)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (loaded := runtime) (cs := cs) (ip := entry) (found := found)
    (lengthBound := by decide) (runtimeBound := by decide)
    (pointwise := by intro runtime index built bound;exact buildRuntime_gcPatch_getElem? found built (by omega))
  exact fullImage_native_cpu_step_restrict reference (fullCompile_gc_patch_returned_core profiles before compiled runtime cs found entry)

end SlispCompiler.Correctness
