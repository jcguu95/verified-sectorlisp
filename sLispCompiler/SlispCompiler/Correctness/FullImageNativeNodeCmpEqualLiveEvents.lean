import SlispCompiler.Correctness.FullImageNativeCmpAxLiveLoaded
import SlispCompiler.Correctness.FullImageNativeNodeCmpEqualEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_node_cmp_equal_live_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site body limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (block : NativeDispatchNodePrefixLoaded image before.bus.machine.arch node site body)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+6≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=nativeDispatchNodeAfterEqualBranch node before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.prefetch.bytes=(if (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero then []
        else if (site+3)%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=(if (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero then final.bus.machine.arch.ip
        else BitVec.ofNat 16 (site+5+(if (site+3)%2=0 then 0 else 1))) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨middle,cmpEvent,cmpRun,cmpCore,cmpArch,cmpCommon,cmpQueue,cmpNext,cmpWords,cmpReady⟩ :=
    fullImage_native_dispatch_node_cmp_successor_live profiles haltProfile waitProfile pre  block.cmp cs fixed (by omega)
      entry queue next (block.cmp_next_byte cs) platform ready
  have cmpMemory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [cmpArch];rfl
  have cmpSegments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [cmpArch];rfl
  have middlePrefix := block.memory_frame cmpMemory
  have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [cmpSegments];exact cs
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [cmpSegments];exact fixed
  have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+3) := by
    rw [cmpArch]
    change before.bus.machine.arch.ip+3=BitVec.ofNat 16 (site+3)
    rw [entry];exact BitVec.ofNat_add_ofNat site 3
  let queued : Bool := decide ((site+3)%2=1)
  have queuedOdd : queued=true → (site+3)%2=1 := of_decide_eq_true
  have branchQueue : middle.bus.machine.prefetch.bytes=if queued then [(FullImageNativeBranchKind.equal).opcode] else [] := by
    rw [cmpQueue]
    by_cases even : site%2=0
    · simp [queued,Nat.add_mod,even,FullImageNativeBranchKind.opcode]
    · have odd : site%2=1 := by omega
      simp [queued,Nat.add_mod,even,odd,FullImageNativeBranchKind.opcode]
  have branchNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+3)+(if queued then 1 else 0)) := by
    rw [cmpNext]
    by_cases even : site%2=0
    · simp [queued,Nat.add_mod,even]
    · have odd : site%2=1 := by omega
      simp [queued,Nat.add_mod,even,odd]
  have middleReady : FullImageNativeEventReady middle middle := {cmpReady with inputs := rfl}
  let final := fullImageNativeBranchReturned .equal queued profiles (site+3) middle
  have branchRun := fullImage_native_branch_event_step .equal queued profiles haltProfile waitProfile
    (middlePrefix.equal_event_bytes middleCS) middleFixed (by omega) branchQueue branchNext queuedOdd middleReady.owner platform
    middleReady.world middleReady.running middleReady.noReset middleReady.previousReset middleReady.boundary middleReady.idle
    middleReady.acknowledge middleReady.decision
  have branchCore := fullImage_native_branch_returned_core .equal queued profiles (site+3) middle (middlePrefix.equal_event_bytes middleCS) middleIP
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_branch_returned_frame .equal queued profiles (site+3) middle
  have common := cmpCommon.readonly_control memory segments regs (by rw [flags])
  have finalArch : final.bus.machine.arch=nativeDispatchNodeAfterEqualBranch node before.bus.machine.arch := by
    rw [arch,fullImage_native_branch_arch,cmpArch];rfl
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
    exact cmpWords offset
  obtain ⟨finalQueue,finalNext⟩ := fullImage_native_branch_returned_successor_queue .equal queued profiles (site+3) middle 0xe9
    middleFixed (by omega) (middlePrefix.equal_next_byte middleCS) queuedOdd
  have taken : FullImageNativeBranchKind.equal.taken middle.bus.machine.arch=(nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero := by
    rw [cmpArch];rfl
  rw [taken] at finalQueue finalNext
  have cursor : final.bus.machine.prefetch.nextOffset=(if (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero then final.bus.machine.arch.ip
      else BitVec.ofNat 16 (site+5+(if (site+3)%2=0 then 0 else 1))) := by
    rw [← congrArg (fun st : ArchitecturalState => st.ip) arch] at finalNext
    exact finalNext
  exact ⟨final,_,.next cmpRun (.next branchRun (.refl _)),.succ cmpCore (.succ branchCore (.zero _)),
    finalArch,common,finalQueue,cursor,finalWords,cmpReady.trans (fullImage_native_branch_returned_ready .equal queued profiles (site+3) middle middleReady)⟩

end SlispCompiler.Correctness
