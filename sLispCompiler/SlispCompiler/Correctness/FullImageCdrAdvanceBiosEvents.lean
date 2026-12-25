import SlispCompiler.Correctness.FullImageAssocScasQueue
import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SectorLisp.X86.CdrMachine

/- Actual overlapping CDR384 opcode and386 cursor reuse existing SCASW action.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_cdr_advance_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (next : machine.prefetch.nextOffset = 384) :
    machine.arch.memory (fullImageRetCodeAddress machine) = 0xaf ∧ fullImageRetCodeWord machine = 0x8baf := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset := 384) (length := 2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 384) = 0xaf := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 385) = 0x8b := window 1 (by decide)
  refine ⟨by simpa only [fullImageRetCodeAddress,next,cs] using low,?_⟩
  unfold fullImageRetCodeWord SectorLisp.X86.read16
  rw [fullImageRetCodeAddress,next,cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 384+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 385 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
  rfl

def fullCompile_cdr_advance_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 384) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0xaf
  bytes := [0xaf],decoded := fullImageAssocScasDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0xaf fresh (fullCompile_cdr_advance_word compiled runtime cs next).1 owner }

/-- Real AF/8B refill and arbitrary ES word read construct the same event/CPU
endpoint. Status flags are calculated; ES=DS is not assumed. -/
theorem fullCompile_cdr_advance_bios_events
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=384)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xaf)
        (fullImageGcReadEpochEvents (fullImageAssocScasBeats before.bus.machine.arch))
        (fullImageAssocScasBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocScasReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageAssocScasReturned profiles before).bus.machine.arch ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocScasReturned profiles before).bus.machine.arch ∧
    (fullImageAssocScasReturned profiles before).bus.machine.arch=SectorLisp.X86.cdr1 before.bus.machine.arch ∧
    FullImageCallPre image semantic (fullImageAssocScasReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
    DataBytesLoaded image (fullImageAssocScasReturned profiles before).bus.machine.arch ∧
    (∀ offset : Word,SectorLisp.X86.loadWord (fullImageAssocScasReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImagePairlisQueuedQuiet before (fullImageAssocScasReturned profiles before) 0x8b 385 386 := by
  let parsed := fullCompile_cdr_advance_parsed compiled pre.runtimeWrites pre.codeSegment quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageAssocScasData before).bus before.inputs.hold=none := by
    simpa [fullImageAssocScasData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageAssocScasData before)
    (fullImageAssocScasAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocScasBeats before.bus.machine.arch))
      (fullImageAssocScasBeats before.bus.machine.arch) (fullImageAssocScasRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocScasData before) (fullImageAssocScasArch before.bus.machine.arch) rfl history
      (fullImage_assoc_scas_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocScasReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocScasRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_assoc_scas_returned_arch profiles before).trans (fullImage_assoc_scas_arch before.bus.machine.arch)
  have window := fullCompile_assoc_originalWindow compiled pre.runtimeWrites (offset:=384) (length:=2) (by decide) (by decide)
  have fetched := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry (by decide)
    (by rw [SectorLisp.X86.Binary.size];decide)
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base .scasw)),1) := by
    have certificate : SectorLisp.X86.ArchitectureCore.decode
        (((List.range 2).map (fun i => SectorLisp.X86.binaryByte (384+i)))++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
        some (.base (.base (.base .scasw)),1) := rfl
    rw [←fetched,List.take_append_drop] at certificate
    exact certificate
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageAssocScasReturned profiles before).bus.machine.arch := by
    rw [same];exact fullImageCons_base_cpu decoded
  have common : FullImageCallPre image semantic (fullImageAssocScasReturned profiles before).bus.machine.arch limit reserve localEnvironment := by
    rw [fullImage_assoc_scas_returned_arch];exact fullImage_assoc_scas_resources pre
  have loaded : DataBytesLoaded image (fullImageAssocScasReturned profiles before).bus.machine.arch := by
    intro i byte member;rw [fullImage_assoc_scas_returned_arch];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord (fullImageAssocScasReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [fullImage_assoc_scas_returned_arch];exact fullImage_assoc_scas_caller_word _ _
  have next : before.bus.machine.prefetch.nextOffset=384 := quiet.cursor.trans entry
  have word := (fullCompile_cdr_advance_word compiled pre.runtimeWrites pre.codeSegment next).2
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue : (fullImageAssocScasReturned profiles before).bus.machine.prefetch.bytes=[0x8b] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[0x8b]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next,word] <;> decide
  have cursor : (fullImageAssocScasReturned profiles before).bus.machine.prefetch.nextOffset=386 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=386
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next]
  have ip : (fullImageAssocScasReturned profiles before).bus.machine.arch.ip=385 := by
    rw [fullImage_assoc_scas_returned_arch];change before.bus.machine.arch.ip+1=385;rw [entry];rfl
  have ready : FullImagePairlisQueuedQuiet before (fullImageAssocScasReturned profiles before) 0x8b 385 386 :=
    ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_scas_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_assoc_scas_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,same,common,loaded,words,ready⟩
end SlispCompiler.Correctness
