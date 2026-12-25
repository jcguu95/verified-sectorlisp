import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_cons_guard_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeConsGuardBranchCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_cpu (nativeConsGuardLoaded_of_code found baseBound (by simpa using four) code) cs entry


/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/

theorem fullCompile_cons_guard_tail_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeConsGuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_cpu (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeConsGuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_cpu (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry

/-- The non-taken JC preserves the real queue; skip consumes its retainedE9
or refills afresh, then flushes. Both Core steps and all resource frames refer
to the SAME two-instruction event witness. -/

theorem fullCompile_cons_heap_cmp_returned_cpu {text : String} {image : Image} {target start : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 start) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before).bus.machine.arch := by
  rw [(fullImageCons_heap_cmp_returned_frame profiles (BitVec.ofNat 16 start) before).1,
    fullImageCons_heap_cmp_arch]
  obtain ⟨chosen,chosenFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapCmpCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  exact nativeCons_label6_heapCmp_cpu (nativeConsHeapCmpLoaded_of_code baseBound bytes code) cs (by
    change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12)
    simpa only [location] using entry)

theorem fullCompile_cons_heap_tail_returned_cpu {text : String} {image : Image} {target start : Nat}
    (kind : FullImageConsHeapTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (start+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageConsHeapTailReturned kind profiles start before).bus.machine.arch := by
  rw [fullImageCons_heap_tail_returned_arch,fullImageCons_heap_tail_arch]
  obtain ⟨chosen,overflow,chosenFound,overflowFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapBranchCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  have loaded := nativeConsHeapBranchLoaded_of_code baseBound bytes code
  cases kind with
  | branch =>
      exact nativeCons_heapBranch_cpu loaded cs (by
        change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12+4)
        simpa only [location,FullImageConsHeapTailKind.offset] using entry)
  | skip =>
      exact nativeCons_heapSkip_cpu (nativeConsHeapSkipLoaded_of_branch loaded) cs (by
        change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12+6)
        simpa only [location,FullImageConsHeapTailKind.offset] using entry)

theorem fullCompile_cons_allocation_pair_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageConsAllocationPairKind) (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+24+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch := by
  have actual : (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch = kind.arch before.bus.machine.arch := by
    exact Retirement.finish_keeps_actual_arch kind.instruction before.bus.machine
      { (fullImageConsAllocationPairWritten kind queued target before).bus.machine with arch := kind.arch before.bus.machine.arch }
      .completed profiles.trapSampling
  rw [actual,fullImageCons_allocation_pair_arch]
  have loaded := (fullCompile_cons_allocation_code compiled code found).2
  cases kind with
  | xchg => exact nativeCons_allocationXchg_cpu loaded cs entry
  | first => exact nativeCons_allocationFirstStore_cpu loaded cs entry
  | second => exact nativeCons_allocationSecondStore_cpu loaded cs entry

theorem fullCompile_cons_patch_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (entry : before.bus.machine.arch.ip = 240) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageNativeJumpReturned false profiles 240 (fullImageConsPatchDisplacement target) before).bus.machine.arch := by
  rw [fullImage_native_jump_returned_eq]
  apply fullImageCons_selectedPatch_cpu
    (offset := 240) (length := 6) (label := 6)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (loaded := runtime) (cs := cs) (ip := entry) (found := found)
    (lengthBound := by decide) (runtimeBound := by decide)
  intro runtime index built bound
  exact buildRuntime_consPatch_getElem? found built (by omega)

/-- Actual RAM fetch and patch retirement share the standard arbitrary-word
JMP witness, with unchanged data RAM, stack words and quiet control. -/

theorem fullCompile_cons_lea_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 246) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageConsLeaReturned profiles before).bus.machine.arch := by
  exact fullCompile_consTail_cpu_246 compiled runtime cs entry
end SlispCompiler.Correctness
