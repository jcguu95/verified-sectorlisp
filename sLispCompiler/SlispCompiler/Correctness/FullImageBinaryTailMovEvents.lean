import SlispCompiler.Correctness.FullImageAssocMovEvents
import SlispCompiler.Correctness.FullImageBinaryArgumentsCode

/- Actual276 MOV SI,[BX+SI] bus read and retirement; flags and caller resources survive.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageBinaryTailMovConsumed (machine : Machine) := fullImageFreshTwoConsumed machine 276
def fullImageBinaryTailMovData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageBinaryTailMovConsumed before.bus.machine} before.bus.machine.arch.memory []
def fullImageBinaryTailMovRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageAssocMovDecoded true).instruction before.bus.machine
    (fullImageBinaryTailMovData before) (fullImageAssocMovArch true before.bus.machine.arch)
def fullImageBinaryTailMovReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageBinaryTailMovRetired profiles before) before.inputs

def fullCompile_binary_tail_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=276)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageBinaryTailMovConsumed machine) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_binaryArguments_originalWindow compiled runtime (offset:=276) (length:=2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 276)=0x8b := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 277)=0x30 := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 276=0x308b := by
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 276)=0x308b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 276+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 277 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  have read := fullImage_fresh_two_read true machine 276 queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 276
    bytes := [0x8b,0x30]
    decoded := fullImageAssocMovDecoded true
    actualParse := rfl
    exhausted := rfl
    read := read }


theorem fullCompile_binary_tail_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (entry : before.bus.machine.arch.ip=276)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 276)
        (fullImageGcReadEpochEvents (fullImageAssocMovBeats true before.bus.machine.arch))
        (fullImageAssocMovBeats true before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageBinaryTailMovReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageBinaryTailMovReturned profiles before).bus.machine.arch ∧
    (fullImageBinaryTailMovReturned profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction (fullImageAssocMovSite true)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_binary_tail_mov_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have decoded : parsed.decoded = fullImageAssocMovDecoded true := by rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by rfl
  have decodedLength : parsed.decoded.length = 2 := by rfl
  have grant : BusControl.grantDecision (fullImageBinaryTailMovData before).bus before.inputs.hold = none := by
    simpa [fullImageBinaryTailMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageBinaryTailMovConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageBinaryTailMovData before)
    (fullImageAssocMovAddress true before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats true before.bus.machine.arch))
      (fullImageAssocMovBeats true before.bus.machine.arch) (fullImageBinaryTailMovRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImageBinaryTailMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats true before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImageAssocMovBeats true before.bus.machine.arch) (fullImageBinaryTailMovData before) (fullImageAssocMovArch true before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImageBinaryTailMovData,fullImageAssocMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImageBinaryTailMovConsumed,fullImageFreshTwoConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_assoc_mov_action true profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageBinaryTailMovReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageBinaryTailMovRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (by rfl : (fullImageBinaryTailMovReturned profiles before).bus.machine.arch=fullImageAssocMovArch true before.bus.machine.arch).trans (fullImage_assoc_mov_arch true before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageBinaryTailMovReturned profiles before).bus.machine.arch := by
    rw [same]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift (fullCompile_binary_tail_cpu compiled runtime cs entry)

  have fetch : parsed.events = fullImageFreshTwoEvents true before.bus.machine 276 := by rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_binary_tail_mov_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageBinaryTailMovReturned profiles before).bus
      (fullImageBinaryTailMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageBinaryTailMovReturned,InputControl.afterInstruction,fullImageBinaryTailMovRetired,
    ExecutionPhases.retire,fullImageBinaryTailMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageBinaryTailMovConsumed,fullImageFreshTwoConsumed,fullImageAssocMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_binary_tail_mov_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageBinaryTailMovReturned profiles before).bus.machine.arch.flags
      (fullImageBinaryTailMovReturned profiles before).bus.machine.pending
      (fullImageBinaryTailMovReturned profiles before).bus.machine.recognition
      (fullImageBinaryTailMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageBinaryTailMovReturned,InputControl.afterInstruction,fullImageBinaryTailMovRetired,ExecutionPhases.retire,
      fullImageBinaryTailMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageBinaryTailMovConsumed,
      fullImageFreshTwoConsumed,fullImageAssocMovDecoded,fullImageAssocMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- MOV276 leaves a fresh natural boundary at the actual LODSW278 site. -/
theorem fullImage_binary_tail_mov_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=276)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageBinaryTailMovReturned profiles before) := by
  have cursor : (fullImageBinaryTailMovReturned profiles before).bus.machine.prefetch.nextOffset=
      (fullImageBinaryTailMovReturned profiles before).bus.machine.arch.ip := by
    change 276+2=before.bus.machine.arch.ip+2
    rw [entry]
  exact ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_binary_tail_mov_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_binary_tail_mov_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
