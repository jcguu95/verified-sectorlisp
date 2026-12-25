import SlispCompiler.Correctness.FullImageNativeNodeCmpEqualEvents
import SlispCompiler.Correctness.FullImageNativeNodeJumpLoaded
import SlispCompiler.Correctness.FullImageNativeJumpResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_equal_branch_reset_ip (machine : ArchitecturalState) (target : Word) :
    SectorLisp.X86.setIp (SectorLisp.X86.RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2 machine) target=
      SectorLisp.X86.setIp machine target := by
  cases zero : machine.flags.zero <;> simp [nativeDispatchRootEqualBranchInstruction,SectorLisp.X86.RuntimeCore.execute,
    SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]

/-- All median nodes actually execute three instructions to either their
source body or the JB routing block, with no successful-history premise. -/
theorem fullImage_native_node_prefix3_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site body limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (block : NativeDispatchNodePrefixLoaded image before.bus.machine.arch node site body)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+11≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (if (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero then body else site+11)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,headArch,common,loaded,queueEq,nextEq,words,control⟩ :=
    fullImage_native_node_cmp_equal_events profiles haltProfile waitProfile pre data block cs fixed (by omega) entry queue next platform ready
  have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [headArch,nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
  have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    rw [headArch,nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_segments,nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]
  have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [segments];exact cs
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments];exact fixed
  have middleBlock := block.memory_frame memory
  have middleReady : FullImageNativeEventReady middle middle := {control with inputs := rfl}
  have cmpIP : (nativeDispatchNodeAfterCmp node before.bus.machine.arch).ip=BitVec.ofNat 16 (site+3) := by
    change before.bus.machine.arch.ip+3=BitVec.ofNat 16 (site+3)
    rw [entry];exact BitVec.ofNat_add_ofNat site 3
  cases zero : (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+5) := by
      rw [headArch];exact nativeDispatchRoot_equalBranch_ip_of_not_zero cmpIP zero
    let queued : Bool := decide ((site+5)%2=1)
    have oddQueued : queued=true → (site+5)%2=1 := of_decide_eq_true
    have branchQueue : middle.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
      rw [queueEq,zero]
      by_cases even : (site+3)%2=0
      · have even5 : (site+5)%2=0 := by omega
        simp [queued,even,even5]
      · have odd5 : (site+5)%2=1 := by omega
        simp [queued,even,odd5]
    have branchNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+5)+(if queued then 1 else 0)) := by
      rw [nextEq,zero]
      by_cases even : (site+3)%2=0
      · have even5 : (site+5)%2=0 := by omega
        simp [queued,even,even5]
      · have odd5 : (site+5)%2=1 := by omega
        simp [queued,even,odd5]
    obtain ⟨final,tailEvents,tailRun,tailCore,arch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources queued profiles haltProfile waitProfile common loaded middleBlock.equal_skip middleCS middleFixed
        (by omega) middleIP branchQueue branchNext oddQueued platform middleReady
    have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch) (BitVec.ofNat 16 (site+11)) := by
      rw [arch,headArch,nativeDispatchNodeAfterEqualBranch,fullImage_native_equal_branch_reset_ip]
    have finalReady := control.trans quiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
      by simpa only [zero,Bool.false_eq_true,ite_false] using finalArch,finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+8) := by
      rw [headArch];exact nativeDispatchRoot_equalBranch_ip_of_zero cmpIP zero
    have branchQueue : middle.bus.machine.prefetch.bytes=[] := by simpa only [zero,ite_true] using queueEq
    have branchNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+8) := by
      simpa only [zero,ite_true,middleIP] using nextEq
    obtain ⟨final,tailEvents,tailRun,tailCore,arch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources false profiles haltProfile waitProfile common loaded middleBlock.equal_jump middleCS middleFixed
        (by omega) middleIP branchQueue branchNext (by intro impossible;cases impossible) platform middleReady
    have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch) (BitVec.ofNat 16 body) := by
      rw [arch,headArch,nativeDispatchNodeAfterEqualBranch,fullImage_native_equal_branch_reset_ip]
    have finalReady := control.trans quiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
      by simpa only [zero,ite_true] using finalArch,finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩

end SlispCompiler.Correctness
