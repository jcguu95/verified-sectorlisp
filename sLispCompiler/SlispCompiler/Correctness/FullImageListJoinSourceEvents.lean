import SlispCompiler.Correctness.FullImageRuntimeUntouchedWindow
import SlispCompiler.Correctness.FullImageNativeJumpEvents
import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
/- Actual aligned EB BF at302, using the real RAM word and actual retirement
   queue flush to239. Aided by Muse Spark and Codex. -/
def fullImageListJoinDecoded (displacement : Word) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.jumpNear (.relative displacement),
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageListJoinData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 302} before.bus.machine.arch.memory []
def fullImageListJoinRetired (displacement : Word) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageListJoinDecoded displacement).instruction before.bus.machine (fullImageListJoinData before)
    (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+displacement))
def fullImageListJoinReturned (displacement : Word) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageListJoinRetired displacement profiles before) before.inputs

private theorem list_join_returned_arch (displacement : Word) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageListJoinReturned displacement profiles before).bus.machine.arch=
      SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+displacement) := by
  change (Retirement.finishData (fullImageListJoinDecoded displacement).instruction before.bus.machine
    {(fullImageListJoinData before).bus.machine with arch := (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+displacement))}
    .completed profiles.trapSampling).arch=_
  exact Retirement.finish_keeps_actual_arch _ _ _ _ _

private theorem list_join_returned_frame (displacement : Word) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageListJoinReturned displacement profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageListJoinReturned displacement profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageListJoinReturned displacement profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageListJoinReturned displacement profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags := by
  have arch := list_join_returned_arch displacement profiles before
  have regs := congrArg SectorLisp.X86.State.regs arch
  have memory := congrArg SectorLisp.X86.State.memory arch
  have segments := congrArg SectorLisp.X86.State.segments arch
  have flags := congrArg SectorLisp.X86.State.flags arch
  exact ⟨regs,memory,segments,flags⟩

private theorem list_join_returned_quiet (displacement : Word) (profiles : ExecutionData.Profiles)
    {before : InputControl.State Memory} (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageListJoinReturned displacement profiles before) := by
  have noGrant : BusControl.grantDecision (fullImageListJoinReturned displacement profiles before).bus (fullImageListJoinReturned displacement profiles before).inputs.hold=none := by
    simpa [BusControl.grantDecision,fullImageListJoinReturned,InputControl.afterInstruction,fullImageListJoinRetired,ExecutionPhases.retire,
      fullImageListJoinDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.reinitialize,fullImageListJoinData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,quiet.unlocked] using quiet.noGrant
  have decision : InterruptControl.chooseBoundary (fullImageListJoinReturned displacement profiles before).bus.machine.arch.flags
      (fullImageListJoinReturned displacement profiles before).bus.machine.pending (fullImageListJoinReturned displacement profiles before).bus.machine.recognition
      (fullImageListJoinReturned displacement profiles before).inputs.intr=.executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageListJoinReturned,InputControl.afterInstruction,fullImageListJoinRetired,fullImageListJoinData,ExecutionPhases.retire,
        ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageListJoinDecoded,Retirement.finishData,
        Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,Prefetch.reinitialize,SectorLisp.X86.setIp,
        InterruptControl.chooseBoundary,sampling,quiet.noNmi,quiet.noIntr,quiet.noTrap]
  exact
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,noGrant,decision⟩


theorem fullCompile_list_join_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=302) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch world world [] ∧
      (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.ip=239 ∧
      (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch world keyboardCursor ∧
      (∀ offset : Word,SectorLisp.X86.loadWord (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before) := by
  have window := (fullCompile_list_join_pop_untouched_windows compiled pre.runtimeWrites).1
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 302)=0xeb := by
    rw [pre.codeSegment];exact window 0 (by decide)
  have displacement : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 303)=0xbf := by
    rw [pre.codeSegment];exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have pair := fullImageCode_word_bytes before.bus.machine 302 fixed (by decide)
  have low := pair.1.trans opcode
  have high := pair.2.trans displacement
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 302)).aligned=true :=
    (fullImageCode_alignment before.bus.machine 302 fixed (by decide)).trans (by decide)
  have read := fullImage_fresh_two_read true before.bus.machine 302 quiet.queue (quiet.cursor.trans entry) quiet.owner aligned
  change BusAccess.lowByte (fullImageFreshTripleWord before.bus.machine (302 : Word))=0xeb at low
  change BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (302 : Word))=0xbf at high
  rw [low,high] at read
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine (fullImageFreshTwoConsumed before.bus.machine 302)
      before.bus.machine.arch.memory before.bus.machine.arch.memory := {
    events:=fullImageFreshTwoEvents true before.bus.machine 302,bytes:=[0xeb,0xbf],decoded:=fullImageListJoinDecoded (Decode.signedByte 0xbf),
    actualParse:=rfl,exhausted:=rfl,read:=read }
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageListJoinRetired (Decode.signedByte 0xbf) profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageListJoinData before) (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+(Decode.signedByte 0xbf))) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (ExecutionData.Action.jump _ _ _ _ _ _
        (JumpBus.Action.nearRelative before.bus.machine.arch before.bus.machine.arch.memory (Decode.signedByte 0xbf)))
  have canOperate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run := RunControl.Step.ordinary (haltProfile:=haltProfile) (waitProfile:=waitProfile) _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageListJoinRetired (Decode.signedByte 0xbf) profiles before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)
  have bytes := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry (by decide) (by rw [SectorLisp.X86.Binary.size];decide)
  have literal : (List.range 2).map (fun i=>SectorLisp.X86.binaryByte (302+i))=[0xeb,0xbf] := by decide
  rw [literal] at bytes
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0xeb,0xbf]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.jumpRelative (SectorLisp.X86.signedByte 191),2) := by rfl
  rw [←bytes,List.take_append_drop] at decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch := by
    refine ⟨false,?_⟩
    rw [list_join_returned_arch]
    change SectorLisp.X86.RuntimeCore.stepWithAuxiliary false before.bus.machine.arch=
      some (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+(Decode.signedByte 0xbf)))
    simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded,SectorLisp.X86.RuntimeCore.execute,
      show SectorLisp.X86.signedByte 191=((Decode.signedByte 0xbf) : Word) from by rfl]
  have ip : (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.ip=239 := by
    have arch := list_join_returned_arch (Decode.signedByte 0xbf) profiles before
    have actual := congrArg SectorLisp.X86.State.ip arch
    change (fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before).bus.machine.arch.ip=
      before.bus.machine.arch.ip+2+Decode.signedByte 0xbf at actual
    rw [actual,entry]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,Decode.signedByte,BitVec.toNat_ofNat,
      show (302 : Word).toNat=302 by decide,show (239 : Word).toNat=239 by decide,
      show (2 : Word).toNat=2 by decide,show (0xbf : Byte).toNat=191 by decide,
      show ¬(191 : Nat)<128 by decide,ite_false]
  obtain ⟨regs,memory,segments,flags⟩ := list_join_returned_frame (Decode.signedByte 0xbf) profiles before
  have resumed := list_join_returned_quiet (Decode.signedByte 0xbf) profiles quiet
  have common := pre.readonly_register_frame memory segments (congrFun regs .cx) (congrFun regs .bp)
    (congrFun regs .sp) (congrFun regs .bx) (congrArg (fun flags=>flags.direction) flags)
  exact ⟨_,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),ip,regs,memory,segments,flags,
    common,keyboard.memory_frame memory,by intro offset;simp only [SectorLisp.X86.loadWord,memory,segments],resumed⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_join_source_events
