import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
import SlispCompiler.Correctness.FullImageNativeCons14SourceEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- A base decoder certificate retains the actual CPU instruction, excluding
software interrupts and IRET while preserving its admitted AF choice. -/
theorem fullImageCons_base_cpu {st : State} {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : ArchitectureCore.decode (fetch st)=some (.base instruction,length)) :
    RuntimeCore.Step st (RuntimeCore.execute false instruction length st) := by
  have cpu := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpu]⟩

theorem nativeCons_label6_cmp_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsCmpInstruction 4 machine) := by
  have fetched := fetch_nativeCons_guard loaded cs ip
  have decoded := nativeCons_label6_decode ((fetch machine).drop 4)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_label6_guardBranch_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeCons_guardBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_label6_heapCmp_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapCmpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine) := by
  have fetched := fetch_nativeCons_heapCmp loaded cs ip
  have decoded := nativeCons_label6_heapCmp_decode ((fetch machine).drop 4)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_heapBranch_cpu {image : Image} {machine : State}
    {target overflowTarget : Nat}
    (loaded : NativeConsHeapBranchLoaded image machine target overflowTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+4)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine) := by
  have fetched := fetch_nativeCons_heapBranch loaded cs ip
  have decoded := nativeCons_label6_heapBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_guardSkip_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine) := by
  have fetched := fetch_nativeCons_guardSkip loaded cs ip
  have decoded := nativeCons_guardSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_heapSkip_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+6)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine) := by
  have fetched := fetch_nativeCons_heapSkip loaded cs ip
  have decoded := nativeCons_guardSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_allocationXchg_cpu {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+12)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 machine) := by
  have fetched := fetch_nativeCons_allocationXchg loaded cs ip
  have decoded := nativeCons_allocationXchg_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_allocationFirstStore_cpu {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+14)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
        machine) := by
  have fetched := fetch_nativeCons_allocationFirstStore loaded cs ip
  have decoded := nativeCons_allocationFirstStore_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_allocationSecondStore_cpu {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+16)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
        machine) := by
  have fetched := fetch_nativeCons_allocationSecondStore loaded cs ip
  have decoded := nativeCons_allocationSecondStore_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem nativeCons_allocationJump_cpu {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+18)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
        machine) := by
  have fetched := fetch_nativeCons_allocationJump loaded cs ip
  have decoded := nativeCons_allocationJump_decode target ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem fullImageCons_selectedPatch_cpu {image : Image} {machine : State}
    {offset length label target : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (unique : OffsetUnique image.runtimeCode)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 offset)
    (found : lookupLabel image.labels label = .ok target)
    (lengthBound : 3 ≤ length) (runtimeBound : offset+3 ≤ 471)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index < 3 →
      runtime[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]?) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))) 3 machine) := by
  exact fullImageCons_base_cpu (patchedRuntime_selectedPatch_decode shape unique loaded cs ip found lengthBound runtimeBound pointwise)

theorem fullCompile_consTail_cpu_246 {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 246) :
    RuntimeCore.Step machine (consTail246After machine) := by
  have core := fullCompile_consTail_decode_246 compiled loaded cs ip
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base consTail246Instruction,3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode consTail246Instruction
    rw [core]
  exact fullImageCons_base_cpu decoded

theorem fullImageConsOriginal_cpu_step {image : Image} {st : State}
    {offset count length : Nat} {instruction : Instruction}
    (loaded : RuntimeOriginalWindowLoaded image st offset count)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ip : st.ip=BitVec.ofNat 16 offset) (countBound : count ≤ 6)
    (bound : offset+count ≤ 471)
    (certificate : ∀ suffix, decode
      (((List.range count).map (fun i => binaryByte (offset+i)))++suffix)=
        some (instruction,length)) :
    RuntimeCore.Step st (execute instruction length st) := by
  have fetched := fetch_runtimeOriginalWindow_prefix loaded cs ip countBound
    (by rw [Binary.size]; omega)
  have core := certificate ((fetch st).drop count)
  rw [← fetched,List.take_append_drop] at core
  have decoded : ArchitectureCore.decode (fetch st)=
      some (.base (.base (.base (.core instruction))),length) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode FullCore.decode
    rw [core]
  exact fullImageCons_base_cpu decoded

theorem fullImageConsCpu_steps_trans {n m : Nat} {before middle final : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle final) :
    RuntimeCore.Steps (n+m) before final := by
  induction first with
  | zero => simpa using last
  | succ step tail ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)
theorem fullImageConsCpu_single_restrict {before reference final : State}
    (cpu : RuntimeCore.Step before reference) (actual : ArchitectureCore.Steps 1 before final) :
    RuntimeCore.Steps 1 before final := by
  cases actual with
  | succ step tail =>
    cases tail
    exact .succ (fullImage_native_cpu_step_restrict cpu step) (.zero _)

open SectorLisp.Intel8086
theorem fullImageCons_ret_fresh_returned_cpu (profiles : ExecutionData.Profiles)
    (before : InputControl.State SectorLisp.X86.Memory)
    (cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xc3) :
    RuntimeCore.Step before.bus.machine.arch (fullImageRetFreshReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0xc3 := by
    simpa only [fullImageRetCodeAddress,cursor] using opcode
  have fetched : fetch before.bus.machine.arch=195::(fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : RuntimeCore.decode (fetch before.bus.machine.arch)=some (.base (.base (.core .ret)),1) := by rw [fetched];rfl
  exact ArchitectureCore.base_step_restrict decoded (fullImage_ret_fresh_returned_core profiles before cursor opcode)

end SlispCompiler.Correctness
