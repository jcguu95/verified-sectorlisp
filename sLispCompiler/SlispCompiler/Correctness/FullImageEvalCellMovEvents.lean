import SlispCompiler.Correctness.FullImageAssocMovEvents
import SlispCompiler.Correctness.FullImageEvalCellHeaderCpu

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvalCellMovConsumed (machine : Machine) := fullImageFreshTwoConsumed machine 420
def fullImageEvalCellMovData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageEvalCellMovConsumed before.bus.machine} before.bus.machine.arch.memory []
def fullImageEvalCellMovRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageAssocMovDecoded false).instruction before.bus.machine
    (fullImageEvalCellMovData before) (fullImageAssocMovArch false before.bus.machine.arch)
def fullImageEvalCellMovReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvalCellMovRetired profiles before) before.inputs

def fullCompile_eval_cell_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=420)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvalCellMovConsumed machine) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evalCellHeader_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 420)=0x8b := window 5 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 421)=0x3c := window 6 (by decide)
  have word : fullImageFreshTripleWord machine 420=0x3c8b := by
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 420)=0x3c8b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 420+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 421 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  have read := fullImage_fresh_two_read true machine 420 queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 420
    bytes := [0x8b,0x3c]
    decoded := fullImageAssocMovDecoded false
    actualParse := rfl
    exhausted := rfl
    read := read }


theorem fullCompile_eval_cell_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (entry : before.bus.machine.arch.ip=420)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 420)
        (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch))
        (fullImageAssocMovBeats false before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvalCellMovReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvalCellMovReturned profiles before).bus.machine.arch ∧
    (fullImageEvalCellMovReturned profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction (fullImageAssocMovSite false)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_eval_cell_mov_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have decoded : parsed.decoded = fullImageAssocMovDecoded false := by rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by rfl
  have decodedLength : parsed.decoded.length = 2 := by rfl
  have grant : BusControl.grantDecision (fullImageEvalCellMovData before).bus before.inputs.hold = none := by
    simpa [fullImageEvalCellMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageEvalCellMovConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageEvalCellMovData before)
    (fullImageAssocMovAddress false before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch))
      (fullImageAssocMovBeats false before.bus.machine.arch) (fullImageEvalCellMovRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImageEvalCellMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats false before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImageAssocMovBeats false before.bus.machine.arch) (fullImageEvalCellMovData before) (fullImageAssocMovArch false before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImageEvalCellMovData,fullImageAssocMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImageEvalCellMovConsumed,fullImageFreshTwoConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_assoc_mov_action false profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageEvalCellMovReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvalCellMovRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (by rfl : (fullImageEvalCellMovReturned profiles before).bus.machine.arch=fullImageAssocMovArch false before.bus.machine.arch).trans (fullImage_assoc_mov_arch false before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvalCellMovReturned profiles before).bus.machine.arch := by
    rw [same]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift (runtimeOriginalWindow_evalCellHeader_cpu
      (fullCompile_evalCellHeader_originalWindow compiled runtime) cs .arguments (Or.inr (Or.inr (Or.inr rfl))) entry)

  have fetch : parsed.events = fullImageFreshTwoEvents true before.bus.machine 420 := by rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_eval_cell_mov_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvalCellMovReturned profiles before).bus
      (fullImageEvalCellMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvalCellMovReturned,InputControl.afterInstruction,fullImageEvalCellMovRetired,
    ExecutionPhases.retire,fullImageEvalCellMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageEvalCellMovConsumed,fullImageFreshTwoConsumed,fullImageAssocMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_eval_cell_mov_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvalCellMovReturned profiles before).bus.machine.arch.flags
      (fullImageEvalCellMovReturned profiles before).bus.machine.pending
      (fullImageEvalCellMovReturned profiles before).bus.machine.recognition
      (fullImageEvalCellMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvalCellMovReturned,InputControl.afterInstruction,fullImageEvalCellMovRetired,ExecutionPhases.retire,
      fullImageEvalCellMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvalCellMovConsumed,
      fullImageFreshTwoConsumed,fullImageAssocMovDecoded,fullImageAssocMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- MOV420 leaves a fresh natural boundary at the actual JE422 site. -/
theorem fullImage_eval_cell_mov_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=420)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageEvalCellMovReturned profiles before) := by
  have cursor : (fullImageEvalCellMovReturned profiles before).bus.machine.prefetch.nextOffset=
      (fullImageEvalCellMovReturned profiles before).bus.machine.arch.ip := by
    change 420+2=before.bus.machine.arch.ip+2
    rw [entry]
  exact ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_eval_cell_mov_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_eval_cell_mov_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
