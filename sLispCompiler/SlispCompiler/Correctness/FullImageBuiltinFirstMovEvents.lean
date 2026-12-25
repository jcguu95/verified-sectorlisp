import SlispCompiler.Correctness.FullImageAssocMovEvents
import SlispCompiler.Correctness.FullImageBuiltinFirstBranchCode

/- Actual256 MOV DI,[SI] bus read and retirement; flags and caller resources survive.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageBuiltinFirstMovConsumed (machine : Machine) := fullImageFreshTwoConsumed machine 256
def fullImageBuiltinFirstMovData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageBuiltinFirstMovConsumed before.bus.machine} before.bus.machine.arch.memory []
def fullImageBuiltinFirstMovRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageAssocMovDecoded false).instruction before.bus.machine
    (fullImageBuiltinFirstMovData before) (fullImageAssocMovArch false before.bus.machine.arch)
def fullImageBuiltinFirstMovReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageBuiltinFirstMovRetired profiles before) before.inputs

def fullCompile_builtin_first_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=256)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageBuiltinFirstMovConsumed machine) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_builtinFirstBranch_originalWindow compiled runtime (offset:=256) (length:=2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 256)=0x8b := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 257)=0x3c := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 256=0x3c8b := by
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 256)=0x3c8b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 256+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 257 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  have read := fullImage_fresh_two_read true machine 256 queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 256
    bytes := [0x8b,0x3c]
    decoded := fullImageAssocMovDecoded false
    actualParse := rfl
    exhausted := rfl
    read := read }


theorem fullCompile_builtin_first_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (entry : before.bus.machine.arch.ip=256)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 256)
        (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch))
        (fullImageAssocMovBeats false before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageBuiltinFirstMovReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch ∧
    (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction (fullImageAssocMovSite false)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_builtin_first_mov_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have decoded : parsed.decoded = fullImageAssocMovDecoded false := by rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by rfl
  have decodedLength : parsed.decoded.length = 2 := by rfl
  have grant : BusControl.grantDecision (fullImageBuiltinFirstMovData before).bus before.inputs.hold = none := by
    simpa [fullImageBuiltinFirstMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageBuiltinFirstMovConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageBuiltinFirstMovData before)
    (fullImageAssocMovAddress false before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch))
      (fullImageAssocMovBeats false before.bus.machine.arch) (fullImageBuiltinFirstMovRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImageBuiltinFirstMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImageAssocMovBeats false before.bus.machine.arch) (fullImageBuiltinFirstMovData before) (fullImageAssocMovArch false before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImageBuiltinFirstMovData,fullImageAssocMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImageBuiltinFirstMovConsumed,fullImageFreshTwoConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_assoc_mov_action false profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageBuiltinFirstMovReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageBuiltinFirstMovRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (by rfl : (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch=fullImageAssocMovArch false before.bus.machine.arch).trans (fullImage_assoc_mov_arch false before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch := by
    rw [same]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift (fullCompile_builtin_first_cpu compiled runtime cs entry)

  have fetch : parsed.events = fullImageFreshTwoEvents true before.bus.machine 256 := by rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_builtin_first_mov_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageBuiltinFirstMovReturned profiles before).bus
      (fullImageBuiltinFirstMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageBuiltinFirstMovReturned,InputControl.afterInstruction,fullImageBuiltinFirstMovRetired,
    ExecutionPhases.retire,fullImageBuiltinFirstMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageBuiltinFirstMovConsumed,fullImageFreshTwoConsumed,fullImageAssocMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_builtin_first_mov_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch.flags
      (fullImageBuiltinFirstMovReturned profiles before).bus.machine.pending
      (fullImageBuiltinFirstMovReturned profiles before).bus.machine.recognition
      (fullImageBuiltinFirstMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageBuiltinFirstMovReturned,InputControl.afterInstruction,fullImageBuiltinFirstMovRetired,ExecutionPhases.retire,
      fullImageBuiltinFirstMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageBuiltinFirstMovConsumed,
      fullImageFreshTwoConsumed,fullImageAssocMovDecoded,fullImageAssocMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- MOV256 leaves a fresh natural boundary at the actual JE258 site. -/
theorem fullImage_builtin_first_mov_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=256)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageBuiltinFirstMovReturned profiles before) := by
  have cursor : (fullImageBuiltinFirstMovReturned profiles before).bus.machine.prefetch.nextOffset=
      (fullImageBuiltinFirstMovReturned profiles before).bus.machine.arch.ip := by
    change 256+2=before.bus.machine.arch.ip+2
    rw [entry]
  exact ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_builtin_first_mov_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_builtin_first_mov_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
