import SlispCompiler.Correctness.FullImageGcDiCmpEvents
import SlispCompiler.Correctness.FullImageGcDiBranchEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
theorem nativeGc_diCmp_cpu {image : Image} {machine : State} {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeGcDiCmpInstruction 2 machine) := by
  have fetched := fetch_nativeGc_diCmp loaded cs ip
  have decoded := nativeGc_diCmp_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded


theorem nativeGc_diBranch_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+14)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeGc_diBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded


theorem fullCompile_gc_di_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageGcDiCmpReturned profiles target before).bus.machine.arch := by
  rw [(fullImageGc_di_cmp_returned_frame profiles target before).1,fullImageGc_di_cmp_arch]
  obtain ⟨selected,oldTarget,selectedFound,oldFound,baseBound,bytes⟩ := fullCompile_nativeGcDiCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  exact nativeGc_diCmp_cpu (nativeGcDiCmpBranchLoaded_of_code baseBound bytes code) cs entry


theorem fullCompile_gc_di_branch_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+14)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageGcDiBranchReturned profiles target before).bus.machine.arch := by
  unfold fullImageGcDiBranchReturned
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  obtain ⟨selected,oldTarget,selectedFound,oldFound,baseBound,bytes⟩ := fullCompile_nativeGcDiCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  exact nativeGc_diBranch_cpu (nativeGcDiCmpBranchLoaded_of_code baseBound bytes code) cs entry


end SlispCompiler.Correctness
