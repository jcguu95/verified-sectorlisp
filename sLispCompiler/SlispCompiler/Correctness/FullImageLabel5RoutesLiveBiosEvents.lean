import SlispCompiler.Correctness.FullImageLabel5RoutesBiosEvents
import SlispCompiler.Correctness.FullImageNativeConditionalGateLiveBiosEvents

/- Current heap/caller execution interfaces. Original conditional proofs and
the loader snapshot remain unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_label5_routes_live_bios_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site equalTarget notSignTarget limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (queued : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (route : NativeLabel5RouteLoaded image before.bus.machine.arch site equalTarget notSignTarget)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+21≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+2))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x74] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+2)+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+2)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageLabel5RouteCount before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (fullImageLabel5RouteCount before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch
        (BitVec.ofNat 16 (fullImageLabel5RouteTarget equalTarget notSignTarget before.bus.machine.arch)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,common,words,quiet⟩ :=
    fullImage_native_conditional_gate_live_bios_events biosWorld .equal queued profiles haltProfile waitProfile pre 
      (fullImage_native_gate_loaded route.equal_gate cs) cs fixed (by omega) entry queue next oddQueued platform ready
  cases zero : before.bus.machine.arch.flags.zero
  · have middleArch : middle.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 (site+10)) := by
      simpa only [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,zero,Bool.false_eq_true,ite_false,show site+2+8=site+10 by omega] using headArch
    have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [middleArch];rfl
    have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [middleArch];rfl
    have middleRoute := route.memory_frame memory
    have middleCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [segments];exact cs
    have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments];exact fixed
    have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+10) := by rw [middleArch];rfl
    have middleNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+10) := quiet.cursor.trans middleIP
    have middleReady : FullImageNativeEventReady middle middle := {quiet.toNativeReady with inputs:=rfl}
    obtain ⟨last,tailEvents,tailRun,tailCore,tailBios,tailArch,tailCommon,tailWords,tailQuiet⟩ :=
      fullImage_native_conditional_gate_live_bios_events biosWorld .notSign false profiles haltProfile waitProfile common
        (fullImage_native_gate_loaded middleRoute.notSign_gate middleCS) middleCS middleFixed (by omega) middleIP quiet.queue middleNext
        (by intro impossible;cases impossible) platform middleReady
    cases sign : before.bus.machine.arch.flags.sign
    · have lastArch : last.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 notSignTarget) := by
        rw [tailArch,middleArch]
        simp [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,SectorLisp.X86.setIp,sign]
      have completeReady := quiet.toNativeReady.trans tailQuiet.toNativeReady
      exact ⟨last,_,RunControl.steps_trans headRun tailRun,
        by simpa only [fullImageLabel5RouteCount,zero,sign,Bool.false_eq_true,ite_false] using fullImageGcArchitectureCore_steps_trans headCore tailCore,
        by simpa [fullImageLabel5RouteCount,zero,sign] using SectorLisp.X86.bios_execution_append headBios tailBios,
        by simpa only [fullImageLabel5RouteTarget,zero,sign,Bool.false_eq_true,ite_false] using lastArch,
        tailCommon,fun offset => (tailWords offset).trans (words offset),completeReady.fresh tailQuiet.queue tailQuiet.cursor⟩
    · have lastArch : last.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 (site+18)) := by
        rw [tailArch,middleArch]
        simp [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,SectorLisp.X86.setIp,sign,Nat.add_assoc]
      have lastMemory : last.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [lastArch];rfl
      have lastSegments : last.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [lastArch];rfl
      have lastRoute := route.memory_frame lastMemory
      have lastCS : last.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [lastSegments];exact cs
      have lastFixed : last.bus.machine.arch.segments .cs=0x2000 := by rw [lastSegments];exact fixed
      have lastIP : last.bus.machine.arch.ip=BitVec.ofNat 16 (site+18) := by rw [lastArch];rfl
      have lastNext : last.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+18) := tailQuiet.cursor.trans lastIP
      have lastReady : FullImageNativeEventReady last last := {tailQuiet.toNativeReady with inputs:=rfl}
      obtain ⟨final,jumpEvents,jumpRun,jumpCore,jumpArch,finalCommon,finalWords,finalQuiet⟩ :=
        fullImage_native_jump_live_resources false profiles haltProfile waitProfile tailCommon  lastRoute.runtime_jump lastCS lastFixed
          bound lastIP tailQuiet.queue lastNext (by intro impossible;cases impossible) platform lastReady
      have jumpCpu : SectorLisp.X86.RuntimeCore.Step last.bus.machine.arch final.bus.machine.arch := by
        rw [jumpArch];exact fullImage_native_jump_target_cpu lastRoute.runtime_jump lastCS (by omega) lastIP
      have jumpBios : SectorLisp.X86.BiosExecution 1 last.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := .cpu jumpCpu (.zero _ biosWorld)
      have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 415) := by rw [jumpArch,lastArch];rfl
      have completeReady := quiet.toNativeReady.trans (tailQuiet.toNativeReady.trans finalQuiet.toNativeReady)
      exact ⟨final,_,RunControl.steps_trans headRun (RunControl.steps_trans tailRun jumpRun),
        by simpa only [fullImageLabel5RouteCount,zero,sign,Bool.false_eq_true,ite_false,ite_true] using
          fullImageGcArchitectureCore_steps_trans headCore (fullImageGcArchitectureCore_steps_trans tailCore jumpCore),
        by simpa [fullImageLabel5RouteCount,zero,sign] using
          SectorLisp.X86.bios_execution_append headBios (SectorLisp.X86.bios_execution_append tailBios jumpBios),
        by simpa only [fullImageLabel5RouteTarget,zero,sign,Bool.false_eq_true,ite_false,ite_true] using finalArch,
        finalCommon,fun offset => ((finalWords offset).trans (tailWords offset)).trans (words offset),
        completeReady.fresh finalQuiet.queue finalQuiet.cursor⟩
  · exact ⟨middle,headEvents,headRun,
      by simpa only [fullImageLabel5RouteCount,zero,ite_true] using headCore,
      by simpa only [fullImageLabel5RouteCount,zero,ite_true] using headBios,
      by simpa only [fullImageLabel5RouteTarget,zero,ite_true,FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds] using headArch,
      common,words,quiet⟩

end SlispCompiler.Correctness
