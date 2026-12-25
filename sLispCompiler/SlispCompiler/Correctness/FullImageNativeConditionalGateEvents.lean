import SlispCompiler.Correctness.FullImageNativeBranchQueue
import SlispCompiler.Correctness.FullImageNativeJumpResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Exact native conditional gate: short+3, E9 skip+3, and relocated E9. -/
structure FullImageNativeConditionalGateLoaded (image : Image) (machine : ArchitecturalState)
    (kind : FullImageNativeBranchKind) (site target : Nat) : Prop where
  branch : machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 site))=kind.opcode ∧
    machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+1)))=3
  nextByte : machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+2)))=0xe9
  takenJump : NativeGcRelativeJumpLoaded image machine (site+5) target
  skipJump : NativeGcRelativeJumpLoaded image machine (site+2) (site+8)

theorem FullImageNativeConditionalGateLoaded.memory_frame {image : Image} {before after : ArchitecturalState}
    {kind : FullImageNativeBranchKind} {site target : Nat}
    (loaded : FullImageNativeConditionalGateLoaded image before kind site target)
    (memory : after.memory=before.memory) (segments : after.segments=before.segments) :
    FullImageNativeConditionalGateLoaded image after kind site target := by
  constructor
  · rcases loaded.branch with ⟨low,high⟩
    constructor
    · simpa only [memory,segments] using low
    · simpa only [memory,segments] using high
  · simpa only [memory,segments] using loaded.nextByte
  · intro i byte selected;rw [memory];exact loaded.takenJump i byte selected
  · intro i byte selected;rw [memory];exact loaded.skipJump i byte selected

/-- Either branch choice executes exactly two actual instructions and ends at
its real relocation or fresh fallthrough gate, with complete resources. -/
theorem fullImage_native_conditional_gate_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (route : FullImageNativeConditionalGateLoaded image before.bus.machine.arch kind site target)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+8≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch
        (BitVec.ofNat 16 (if kind.taken before.bus.machine.arch then target else site+8)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageNativeBranchReturned kind queued profiles site before
  have run := fullImage_native_branch_event_step kind queued profiles haltProfile waitProfile route.branch fixed (by omega)
    queue next oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_branch_returned_core kind queued profiles site before route.branch entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_branch_returned_frame kind queued profiles site before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have loaded : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have control := fullImage_native_branch_returned_ready kind queued profiles site before ready
  have middleReady : FullImageNativeEventReady middle middle := {control with inputs:=rfl}
  have middleRoute := route.memory_frame memory segments
  have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [segments];exact cs
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments];exact fixed
  obtain ⟨queueEq,nextEq⟩ := fullImage_native_branch_returned_successor_queue kind queued profiles site before 0xe9 fixed
    (by omega) route.nextByte oddQueued
  have reset (address : Word) : SectorLisp.X86.setIp (fullImageNativeBranchArch kind before.bus.machine.arch) address=
      SectorLisp.X86.setIp before.bus.machine.arch address := by
    cases choice : kind.taken before.bus.machine.arch <;> simp [fullImageNativeBranchArch,ControlFlow.conditionalData,
      ControlFlow.branchTaken,FullImageNativeBranchKind.taken,SectorLisp.X86.setIp,choice]
  cases choice : kind.taken before.bus.machine.arch
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) := by
      rw [arch,fullImage_native_branch_arch_ip,choice,entry];exact BitVec.ofNat_add_ofNat site 2
    let jumpQueued : Bool := decide ((site+2)%2=1)
    have jumpOdd : jumpQueued=true → (site+2)%2=1 := of_decide_eq_true
    have jumpQueue : middle.bus.machine.prefetch.bytes=if jumpQueued then [0xe9] else [] := by
      rw [queueEq,choice];by_cases even : site%2=0
      · have e2 : (site+2)%2=0 := by omega
        simp [jumpQueued,even,e2]
      · have o2 : (site+2)%2=1 := by omega
        simp [jumpQueued,even,o2]
    have jumpNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+2)+(if jumpQueued then 1 else 0)) := by
      rw [nextEq,choice];by_cases even : site%2=0
      · have e2 : (site+2)%2=0 := by omega
        simp [jumpQueued,even,e2]
      · have o2 : (site+2)%2=1 := by omega
        simp [jumpQueued,even,o2]
    obtain ⟨final,tailEvents,tailRun,tailCore,finalArch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources jumpQueued profiles haltProfile waitProfile common loaded middleRoute.skipJump middleCS middleFixed
        (by omega) middleIP jumpQueue jumpNext jumpOdd platform middleReady
    have finalReady := control.trans quiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans (.next run (.refl _)) tailRun,
      fullImageGcArchitectureCore_steps_trans (.succ core (.zero _)) tailCore,
      by rw [finalArch,arch,reset];simp only [choice,Bool.false_eq_true,ite_false],finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩
  · have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+5) := by
      rw [arch,fullImage_native_branch_arch_ip,choice,entry]
      exact (congrArg (fun offset : Word => offset+3) (BitVec.ofNat_add_ofNat site 2)).trans (BitVec.ofNat_add_ofNat (site+2) 3)
    have jumpQueue : middle.bus.machine.prefetch.bytes=[] := by simpa only [choice,ite_true] using queueEq
    have jumpNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+5) := by
      rw [choice] at nextEq;exact nextEq.trans (congrArg (fun st : ArchitecturalState => st.ip) arch).symm |>.trans middleIP
    obtain ⟨final,tailEvents,tailRun,tailCore,finalArch,finalCommon,finalData,finalWords,quiet⟩ :=
      fullImage_native_jump_resources false profiles haltProfile waitProfile common loaded middleRoute.takenJump middleCS middleFixed
        (by omega) middleIP jumpQueue jumpNext (by intro impossible;cases impossible) platform middleReady
    have finalReady := control.trans quiet.toNativeReady
    exact ⟨final,_,RunControl.steps_trans (.next run (.refl _)) tailRun,
      fullImageGcArchitectureCore_steps_trans (.succ core (.zero _)) tailCore,
      by rw [finalArch,arch,reset];simp only [choice,ite_true],finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),finalReady.fresh quiet.queue quiet.cursor⟩

end SlispCompiler.Correctness
