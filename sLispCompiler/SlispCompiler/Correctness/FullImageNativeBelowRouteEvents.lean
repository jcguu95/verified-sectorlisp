import SlispCompiler.Correctness.FullImageNativeBelowJumpLoaded
import SlispCompiler.Correctness.FullImageNativeJumpResources
import SlispCompiler.Correctness.FullImageNativeBranchQueue

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual JB block takes two or three instructions according to its
incoming carry, including the native left/right relocations. -/
theorem fullImage_native_below_route_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site left right limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (route : NativeDispatchRootBelowRightLoaded image before.bus.machine.arch site left right)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+22≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+11))
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+11))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if before.bus.machine.arch.flags.carry then 2 else 3) before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 (if before.bus.machine.arch.flags.carry then left else right)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageNativeBranchReturned .below false profiles (site+11) before
  have run := fullImage_native_branch_event_step .below false profiles haltProfile waitProfile (route.below_event_bytes cs) fixed (by omega)
    queue next (by intro impossible;cases impossible) ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_branch_returned_core .below false profiles (site+11) before (route.below_event_bytes cs) entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_branch_returned_frame .below false profiles (site+11) before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have loaded : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have control := fullImage_native_branch_returned_ready .below false profiles (site+11) before ready
  have middleReady : FullImageNativeEventReady middle middle := {control with inputs := rfl}
  have middleRoute := route.memory_frame memory
  have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [segments];exact cs
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments];exact fixed
  obtain ⟨queueEq,nextEq⟩ := fullImage_native_branch_returned_successor_queue .below false profiles (site+11) before 0xe9 fixed
    (by omega) (route.below_next_byte cs) (by intro impossible;cases impossible)
  change middle.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.carry then [] else if (site+11)%2=0 then [] else [0xe9]) at queueEq
  change middle.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.carry then (fullImageNativeBranchArch .below before.bus.machine.arch).ip
    else BitVec.ofNat 16 ((site+11)+2+(if (site+11)%2=0 then 0 else 1))) at nextEq
  cases carry : before.bus.machine.arch.flags.carry
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+13) := by
      rw [arch,fullImage_native_branch_arch_ip]
      change (if before.bus.machine.arch.flags.carry then before.bus.machine.arch.ip+2+3 else before.bus.machine.arch.ip+2)=_
      rw [carry,entry];exact BitVec.ofNat_add_ofNat (site+11) 2
    let queued : Bool := decide ((site+13)%2=1)
    have oddQueued : queued=true → (site+13)%2=1 := of_decide_eq_true
    have jumpQueue : middle.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
      rw [queueEq,carry]
      by_cases even : (site+11)%2=0
      · have even13 : (site+13)%2=0 := by omega
        simp [queued,even,even13]
      · have odd13 : (site+13)%2=1 := by omega
        simp [queued,even,odd13]
    have jumpNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+13)+(if queued then 1 else 0)) := by
      rw [nextEq,carry]
      by_cases even : (site+11)%2=0
      · have even13 : (site+13)%2=0 := by omega
        simp [queued,even,even13]
      · have odd13 : (site+13)%2=1 := by omega
        simp [queued,even,odd13]
    obtain ⟨skipped,skipEvents,skipRun,skipCore,skipArch,skipCommon,skipData,skipWords,skipQuiet⟩ :=
      fullImage_native_jump_resources queued profiles haltProfile waitProfile common loaded middleRoute.skip_jump middleCS middleFixed
        (by omega) middleIP jumpQueue jumpNext oddQueued platform middleReady
    have skipMemory : skipped.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [skipArch];exact memory
    have skipSegments : skipped.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [skipArch];exact segments
    have skipRoute := route.memory_frame skipMemory
    have skipCS : skipped.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [skipSegments];exact cs
    have skipFixed : skipped.bus.machine.arch.segments .cs=0x2000 := by rw [skipSegments];exact fixed
    have skipIP : skipped.bus.machine.arch.ip=BitVec.ofNat 16 (site+19) := by rw [skipArch];rfl
    have skipNext : skipped.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+19) := skipQuiet.cursor.trans skipIP
    have skipReady : FullImageNativeEventReady skipped skipped := {skipQuiet.toNativeReady with inputs := rfl}
    obtain ⟨final,jumpEvents,jumpRun,jumpCore,jumpArch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources false profiles haltProfile waitProfile skipCommon skipData skipRoute.right_jump skipCS skipFixed
        (by omega) skipIP skipQuiet.queue skipNext (by intro impossible;cases impossible) platform skipReady
    have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 right) := by
      rw [jumpArch,skipArch,arch];rfl
    have finalReady := control.trans (skipQuiet.toNativeReady.trans quiet.toNativeReady)
    exact ⟨final,_,RunControl.steps_trans (.next run (.refl _)) (RunControl.steps_trans skipRun jumpRun),
      by simpa only [carry,Bool.false_eq_true,ite_false] using fullImageGcArchitectureCore_steps_trans (.succ core (.zero _)) (fullImageGcArchitectureCore_steps_trans skipCore jumpCore),
      by simpa only [carry,Bool.false_eq_true,ite_false] using finalArch,finalCommon,finalData,
      fun offset => ((finalWords offset).trans (skipWords offset)).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+16) := by
      rw [arch,fullImage_native_branch_arch_ip]
      change (if before.bus.machine.arch.flags.carry then before.bus.machine.arch.ip+2+3 else before.bus.machine.arch.ip+2)=_
      rw [carry,entry]
      simp only [ite_true]
      exact (congrArg (fun offset : Word => offset+3) (BitVec.ofNat_add_ofNat (site+11) 2)).trans (BitVec.ofNat_add_ofNat (site+13) 3)
    have jumpQueue : middle.bus.machine.prefetch.bytes=[] := by simpa only [carry,ite_true] using queueEq
    have jumpNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+16) := by
      rw [carry] at nextEq
      exact nextEq.trans (congrArg (fun st : ArchitecturalState => st.ip) arch).symm |>.trans middleIP
    obtain ⟨final,jumpEvents,jumpRun,jumpCore,jumpArch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources false profiles haltProfile waitProfile common loaded middleRoute.left_jump middleCS middleFixed
        (by omega) middleIP jumpQueue jumpNext (by intro impossible;cases impossible) platform middleReady
    have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 left) := by
      rw [jumpArch,arch];rfl
    have finalReady := control.trans quiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans (.next run (.refl _)) jumpRun,
      by simpa only [carry,ite_true] using fullImageGcArchitectureCore_steps_trans (.succ core (.zero _)) jumpCore,
      by simpa only [carry,ite_true] using finalArch,finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩

end SlispCompiler.Correctness
