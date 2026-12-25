import SlispCompiler.Correctness.FullImageGcRouteSuffixEvents
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual JC result admits one old-arm jump or two fresh-arm jumps.
Every read is supplied by successful compiler relocation and real queue state. -/
theorem fullCompile_gc_route_suffix_cpu_event_execution {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = fullImageGcDiBranchIp target before.bus.machine.arch.flags.carry)
    (queue : before.bus.machine.prefetch.bytes = fullImageGcDiBranchQueue target before.bus.machine.arch.flags.carry)
    (next : before.bus.machine.prefetch.nextOffset = fullImageGcDiBranchCursor target before.bus.machine.arch.flags.carry)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ oldTarget freshTarget final events,
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if before.bus.machine.arch.flags.carry then 1 else 2)
        before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (if before.bus.machine.arch.flags.carry then oldTarget else freshTarget) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageNativeJumpFrame before final := by
  obtain ⟨oldTarget,freshTarget,oldFound,freshFound,baseBound,bound,skipCode,oldCode,freshCode⟩ := fullCompile_gc_route_jump_slices compiled found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  cases carry : before.bus.machine.arch.flags.carry
  · let queued : Bool := decide (target % 2 ≠ 0)
    have skipLoaded := nativeGcRelativeJumpLoaded_of_code (site := target+16) (target := target+22) (by omega) skipCode code
    have skipEntry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+16) := by simpa [fullImageGcDiBranchIp,carry] using entry
    have skipQueue : before.bus.machine.prefetch.bytes = if queued then [0xe9] else [] := by
      by_cases even : target % 2 = 0
      all_goals simpa [queued,fullImageGcDiBranchQueue,carry,even] using queue
    have skipNext : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 ((target+16)+(if queued then 1 else 0)) := by
      by_cases even : target % 2 = 0
      all_goals simpa [queued,fullImageGcDiBranchCursor,carry,even,Nat.add_assoc] using next
    have skipOdd : queued = true → (target+16) % 2 = 1 := by
      intro isQueued; simp only [queued,decide_eq_true_eq] at isQueued; omega
    obtain ⟨middle,firstEvents,firstTrace,firstCore,middleIp,middleQueue,middleCursor,firstFrame⟩ :=
      fullImage_native_jump_cpu_event_execution queued profiles haltProfile waitProfile skipLoaded cs fixed (by omega)
        skipEntry skipQueue skipNext skipOdd owner platform coherent running noReset previousReset boundary idle noAcknowledge
        decision unlocked noGrant noNmi noIntr noTrap
    have middleCode : CodeBytesLoaded image middle.bus.machine.arch := by
      intro offset byte selected; rw [firstFrame.memory]; exact code offset byte selected
    have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by rw [firstFrame.segments]; exact cs
    have middleFixed : middle.bus.machine.arch.segments .cs = 0x2000 := by rw [firstFrame.segments]; exact fixed
    have freshLoaded := nativeGcRelativeJumpLoaded_of_code (site := target+22) (target := freshTarget) (by omega) freshCode middleCode
    have middleNext : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 ((target+22)+(if false then 1 else 0)) := by
      simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using middleCursor.trans middleIp
    have middleReset : middle.inputs.reset = false := by rw [firstFrame.inputs]; exact noReset
    have middleIntr : middle.inputs.intr = false := by rw [firstFrame.inputs]; exact noIntr
    have middleTrap : middle.bus.machine.arch.flags.trap = false := by rw [firstFrame.flags]; exact noTrap
    obtain ⟨final,secondEvents,secondTrace,secondCore,finalIp,finalQueue,finalCursor,secondFrame⟩ :=
      fullImage_native_jump_cpu_event_execution false profiles haltProfile waitProfile freshLoaded middleCs middleFixed (by omega)
        middleIp middleQueue middleNext (by intro impossible; cases impossible) (firstFrame.owner.trans owner) platform
        (firstFrame.world.trans firstFrame.memory.symm) firstFrame.running middleReset (firstFrame.reset.trans previousReset)
        (firstFrame.phase.trans boundary) (firstFrame.idle.trans idle) (firstFrame.ack.trans noAcknowledge) firstFrame.decision
        firstFrame.unlocked firstFrame.grant (firstFrame.nmi.trans noNmi) middleIntr middleTrap
    refine ⟨oldTarget,freshTarget,final,_,oldFound,freshFound,RunControl.steps_trans firstTrace secondTrace,?_,?_,finalQueue,finalCursor,firstFrame.trans secondFrame⟩
    · simpa only [carry,Bool.false_eq_true,ite_false] using fullImageConsCpu_steps_trans firstCore secondCore
    · simpa only [carry,Bool.false_eq_true,ite_false] using finalIp
  · have oldLoaded := nativeGcRelativeJumpLoaded_of_code (site := target+19) (target := oldTarget) (by omega) oldCode code
    have oldEntry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+19) := by simpa [fullImageGcDiBranchIp,carry] using entry
    have oldQueue : before.bus.machine.prefetch.bytes = if false then [0xe9] else [] := by simpa [fullImageGcDiBranchQueue,carry] using queue
    have oldNext : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 ((target+19)+(if false then 1 else 0)) := by simpa [fullImageGcDiBranchCursor,carry] using next
    obtain ⟨final,events,trace,core,finalIp,finalQueue,finalCursor,frame⟩ :=
      fullImage_native_jump_cpu_event_execution false profiles haltProfile waitProfile oldLoaded cs fixed (by omega)
        oldEntry oldQueue oldNext (by intro impossible; cases impossible) owner platform coherent running noReset previousReset
        boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
    exact ⟨oldTarget,freshTarget,final,events,oldFound,freshFound,trace,by simpa only [carry,ite_true] using core,
      by simpa only [carry,ite_true] using finalIp,finalQueue,finalCursor,frame⟩

end SlispCompiler.Correctness
