import SlispCompiler.Correctness.FullImagePairlisLodsResources
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImageBinaryArgumentsCode

/- Actual LODSW278 opcode and280 cursor reuse the existing DS string action.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_binary_second_lods_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (next : machine.prefetch.nextOffset = 278) :
    machine.arch.memory (fullImageRetCodeAddress machine) = 0xad ∧ fullImageRetCodeWord machine = 0x74ad := by
  have window := fullCompile_binaryArguments_originalWindow compiled runtime (offset := 278) (length := 2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 278) = 0xad := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 279) = 0x74 := window 1 (by decide)
  refine ⟨by simpa only [fullImageRetCodeAddress,next,cs] using low,?_⟩
  unfold fullImageRetCodeWord SectorLisp.X86.read16
  rw [fullImageRetCodeAddress,next,cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 278+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 279 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
  rfl

def fullCompile_binary_second_lods_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 278) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0xad
  bytes := [0xad],decoded := fullImagePairlisLodsDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0xad fresh (fullCompile_binary_second_lods_word compiled runtime cs next).1 owner }

/-- Real AD/74 refill and current DS word read construct the same event/CPU
endpoint. Flags survive and the natural queue retains JE279. -/
theorem fullCompile_binary_second_lods_bios_events
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=278)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xad)
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch=SectorLisp.X86.pairlisArgument before.bus.machine.arch ∧
    FullImageCallPre image semantic (fullImagePairlisLodsReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
    DataBytesLoaded image (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    (∀ offset : Word,SectorLisp.X86.loadWord (fullImagePairlisLodsReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImagePairlisQueuedQuiet before (fullImagePairlisLodsReturned profiles before) 0x74 279 280 := by
  let parsed := fullCompile_binary_second_lods_parsed compiled pre.runtimeWrites pre.codeSegment quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisLodsData before).bus before.inputs.hold=none := by
    simpa [fullImagePairlisLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImagePairlisLodsData before)
    (fullImagePairlisLodsAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
      (fullImagePairlisLodsBeats before.bus.machine.arch) (fullImagePairlisLodsRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_lods_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePairlisLodsReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisLodsRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_lods_returned_arch profiles before).trans (fullImage_pairlis_lods_arch before.bus.machine.arch)
  have window := fullCompile_binaryArguments_originalWindow compiled pre.runtimeWrites (offset:=278) (length:=2) (by decide) (by decide)
  have fetched := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry (by decide)
    (by rw [SectorLisp.X86.Binary.size];decide)
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base .lodsw)),1) := by
    have certificate : SectorLisp.X86.ArchitectureCore.decode
        (((List.range 2).map (fun i => SectorLisp.X86.binaryByte (278+i)))++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
        some (.base (.base (.base .lodsw)),1) := rfl
    rw [←fetched,List.take_append_drop] at certificate
    exact certificate
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch := by
    rw [same];exact fullImageCons_base_cpu decoded
  have common : FullImageCallPre image semantic (fullImagePairlisLodsReturned profiles before).bus.machine.arch limit reserve localEnvironment := by
    rw [fullImage_pairlis_lods_returned_arch,fullImage_pairlis_lods_arch];exact fullImage_pairlis_lods_resources pre
  have loaded : DataBytesLoaded image (fullImagePairlisLodsReturned profiles before).bus.machine.arch := by
    intro i byte member;rw [fullImage_pairlis_lods_returned_arch];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord (fullImagePairlisLodsReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [fullImage_pairlis_lods_returned_arch];rfl
  have next : before.bus.machine.prefetch.nextOffset=278 := quiet.cursor.trans entry
  have word := (fullCompile_binary_second_lods_word compiled pre.runtimeWrites pre.codeSegment next).2
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue : (fullImagePairlisLodsReturned profiles before).bus.machine.prefetch.bytes=[0x74] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[0x74]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next,word] <;> decide
  have cursor : (fullImagePairlisLodsReturned profiles before).bus.machine.prefetch.nextOffset=280 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=280
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next]
  have ip : (fullImagePairlisLodsReturned profiles before).bus.machine.arch.ip=279 := by
    rw [fullImage_pairlis_lods_returned_arch];change before.bus.machine.arch.ip+1=279;rw [entry];rfl
  have ready : FullImagePairlisQueuedQuiet before (fullImagePairlisLodsReturned profiles before) 0x74 279 280 :=
    ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_pairlis_lods_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_pairlis_lods_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,same,common,loaded,words,ready⟩
end SlispCompiler.Correctness
