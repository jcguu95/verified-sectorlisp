import SlispCompiler.Correctness.FullImageNativeNodePrefix3Events
import SlispCompiler.Correctness.FullImageNativeBelowRouteEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageNativeNodeCount (node : Nat) (before : ArchitecturalState) : Nat :=
  if (nativeDispatchNodeAfterCmp node before).flags.zero then 3
  else if (nativeDispatchNodeAfterCmp node before).flags.carry then 5 else 6
def fullImageNativeNodeTarget (node body left right : Nat) (before : ArchitecturalState) : Nat :=
  if (nativeDispatchNodeAfterCmp node before).flags.zero then body
  else if (nativeDispatchNodeAfterCmp node before).flags.carry then left else right

/-- Complete arbitrary median-node execution follows its actual CMP flags:
three instructions to the body, five to the left, or six to the right.
Every endpoint belongs to the SAME event/Core execution with full resources. -/
theorem fullImage_native_node_routes_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site body left right limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (block : NativeDispatchNodePrefixLoaded image before.bus.machine.arch node site body)
    (route : NativeDispatchRootBelowRightLoaded image before.bus.machine.arch site left right)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+22≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (fullImageNativeNodeTarget node body left right before.bus.machine.arch)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,headArch,common,loaded,words,quiet⟩ :=
    fullImage_native_node_prefix3_events profiles haltProfile waitProfile pre data block cs fixed (by omega) entry queue next platform ready
  cases zero : (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.zero
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+11) := by rw [headArch,zero];rfl
    have middleNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+11) := quiet.cursor.trans middleIP
    have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [headArch];rfl
    have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [headArch];rfl
    have middleRoute := route.memory_frame memory
    have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [segments];exact cs
    have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments];exact fixed
    have middleReady : FullImageNativeEventReady middle middle := {quiet.toNativeReady with inputs := rfl}
    obtain ⟨final,tailEvents,tailRun,tailCore,tailArch,finalCommon,finalData,finalWords,tailQuiet⟩ :=
      fullImage_native_below_route_events profiles haltProfile waitProfile common loaded middleRoute middleCS middleFixed bound middleIP quiet.queue middleNext platform middleReady
    have carry : middle.bus.machine.arch.flags.carry=(nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.carry := by rw [headArch];rfl
    rw [carry] at tailCore tailArch
    have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (fullImageNativeNodeTarget node body left right before.bus.machine.arch)) := by
      rw [tailArch,headArch]
      simp only [fullImageNativeNodeTarget,zero,Bool.false_eq_true,ite_false,SectorLisp.X86.setIp]
    have finalCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
    have counted : SectorLisp.X86.ArchitectureCore.Steps (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch := by
      cases carry : (nativeDispatchNodeAfterCmp node before.bus.machine.arch).flags.carry <;>
        simpa only [fullImageNativeNodeCount,zero,Bool.false_eq_true,ite_false,carry,ite_true] using finalCore
    have finalReady := quiet.toNativeReady.trans tailQuiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans headRun tailRun,counted,finalArch,finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh tailQuiet.queue tailQuiet.cursor⟩
  · exact ⟨middle,headEvents,headRun,by simpa only [fullImageNativeNodeCount,zero,ite_true] using headCore,
      by simpa only [fullImageNativeNodeTarget,zero,ite_true] using headArch,common,loaded,words,quiet⟩

end SlispCompiler.Correctness
