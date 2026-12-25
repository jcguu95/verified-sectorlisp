import SlispCompiler.Correctness.FullImageEvalGuardDispatch4Events
import SlispCompiler.Correctness.FullImageNativeGateCpuSteps
import SectorLisp.X86.BiosExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_label4_cmp_cpu {image : Image} {machine : SectorLisp.X86.State}
    (loaded : NativeLabel4GuardLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13)) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false nativeLabel4CmpInstruction 4 machine) := by
  have fetched := fetch_nativeLabel4_guard loaded cs ip
  have decoded := nativeLabel4_cmp_decode ((SectorLisp.X86.fetch machine).drop 4)
  rw [← fetched, List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeLabel4CmpInstruction]⟩

theorem fullImage_native_label4_branch_cpu {image : Image} {machine : SectorLisp.X86.State}
    (loaded : NativeLabel4BranchLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+17)) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false nativeLabel4BranchInstruction 2 machine) := by
  have fetched := fetch_nativeLabel4_branch loaded cs ip
  have decoded := nativeLabel4_branch_decode ((SectorLisp.X86.fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

theorem fullImage_native_label4_skip_cpu {image : Image} {machine : SectorLisp.X86.State}
    (loaded : NativeLabel4TrampolineLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+19)) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false nativeLabel4SkipInstruction 3 machine) := by
  have fetched := fetch_nativeLabel4_skip loaded cs ip
  have decoded := nativeLabel4_skip_decode ((SectorLisp.X86.fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

theorem fullImage_native_dispatch_jump_cpu {image : Image} {machine : SectorLisp.X86.State}
    {target : Nat}
    (loaded : NativeDispatchJumpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+25)) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false
        (nativeDispatchJumpInstruction image target) 3 machine) := by
  have fetched := fetch_nativeDispatchJump loaded cs ip
  have decoded := resolvedRuntimePatch_prefix_decode
    (image.entry+25) target ((SectorLisp.X86.fetch machine).drop 3)
  have decoded' : SectorLisp.X86.ArchitectureCore.decode
      (nativeDispatchJumpBytes image target ++ (SectorLisp.X86.fetch machine).drop 3) =
      some (.base (nativeDispatchJumpInstruction image target),3) := by
    simpa [nativeDispatchJumpBytes,nativeDispatchJumpInstruction,Nat.add_assoc]
      using decoded
  rw [← fetched,List.take_append_drop] at decoded'
  have cpuDecoded := fullImage_native_base_decode_cpu decoded'
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

theorem fullCompile_eval_guard_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  have targetEq : target=image.entry+13 := by have label:=fullCompile_label4 compiled;rw [found] at label;exact Except.ok.inj label
  have actual : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) := by rw [← targetEq];exact entry
  exact fullImage_native_label4_cmp_cpu (fullCompile_nativeLabel4GuardLoaded compiled code) cs actual

theorem fullCompile_eval_guard_tail_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  have targetEq : target=image.entry+13 := by have label:=fullCompile_label4 compiled;rw [found] at label;exact Except.ok.inj label
  cases kind with
  | branch =>
      have actual : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+17) := by simpa only [targetEq,FullImageGcGuardTailKind.offset,Nat.add_assoc] using entry
      exact fullImage_native_label4_branch_cpu (fullCompile_nativeLabel4BranchLoaded compiled code) cs actual
  | skip =>
      have actual : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+19) := by simpa only [targetEq,FullImageGcGuardTailKind.offset,Nat.add_assoc] using entry
      exact fullImage_native_label4_skip_cpu (fullCompile_nativeLabel4TrampolineLoaded compiled code) cs actual

theorem fullCompile_eval_dispatch_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+25)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before).bus.machine.arch := by
  rw [fullImage_native_jump_returned_eq]
  obtain ⟨selected,selectedFound,loaded⟩ := fullCompile_nativeDispatchJumpLoaded compiled code
  rw [found] at selectedFound
  have same : selected=target := (Except.ok.inj selectedFound).symm
  subst selected
  exact fullImage_native_dispatch_jump_cpu loaded cs entry

/-- A separately recognized CPU instruction excludes INT/IRET for the actual
architectural event successor, while retaining every admitted AF choice. -/
theorem fullImage_native_cpu_step_restrict {before reference after : SectorLisp.X86.State}
    (recognized : SectorLisp.X86.RuntimeCore.Step before reference)
    (actual : SectorLisp.X86.ArchitectureCore.Step before after) :
    SectorLisp.X86.RuntimeCore.Step before after := by
  obtain ⟨auxiliary,cpu⟩ := recognized
  cases decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before) with
  | none => simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded] at cpu
  | some pair =>
      rcases pair with ⟨instruction,length⟩
      exact SectorLisp.X86.ArchitectureCore.base_step_restrict decoded actual

end SlispCompiler.Correctness
