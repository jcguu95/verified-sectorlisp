import SlispCompiler.Correctness.FullImageRead180RuntimeCode
import SlispCompiler.Correctness.FullImageRead180MovFrames
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SectorLisp.X86.ReadBuiltinEntryBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- MOV DX,BP changes the DX role to outer pending; ExecutionPre is preserved
at the actual InputControl endpoint. No DX=environment postcondition is asserted.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read180_source_keyboard_event_entry
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=180)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.readBuiltinPrepare before.bus.machine.arch ∧
      final.bus.machine.arch.ip=182 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have window := fullCompile_read180_runtime_window compiled pre.runtimeWrites
  have bytes : FullImageRead180MovBytes before.bus.machine 180 := by
    constructor
    · rw [pre.codeSegment];exact window 0 (by decide)
    · rw [pre.codeSegment];exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let final := fullImageRead180MovReturned false profiles 180 before
  have run := fullImage_read180_mov_event_step false profiles haltProfile waitProfile bytes fixed (by decide)
    quiet.queue (by simpa [entry] using quiet.cursor) (by simp) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_read180_mov_returned_core false profiles 180 before bytes entry
  have fetched := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry (by decide)
    (by rw [SectorLisp.X86.Binary.size];decide)
  have literal : (List.range 2).map (fun i => SectorLisp.X86.binaryByte (180+i))=[137,234] := by decide
  rw [literal] at fetched
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.core (.mov (.reg .dx) (.reg .bp)))),2) := by
    rw [←List.take_append_drop 2 (SectorLisp.X86.fetch before.bus.machine.arch),fetched];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core
  obtain ⟨arch,prefetch,regs,segments,memory,ip,worldEq,inputs⟩ := fullImage_read180_mov_returned_frame profiles false 180 before
  have same : final.bus.machine.arch=SectorLisp.X86.readBuiltinPrepare before.bus.machine.arch := by rw [arch];rfl
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [arch];rfl)
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    have dx : final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .bp := by rw [same];rfl
    have cache := pre.representation.runtime.evaluation.cache
    simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,dx,cache,AssemblyConcrete.readerInput]
  have resumed := fullImage_read180_mov_returned_ready false profiles 180 before quiet.toNativeReady
  have finalQueue : final.bus.machine.prefetch.bytes=[] := by rw [prefetch];rfl
  have finalCursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by rw [prefetch,ip,entry];rfl
  refine ⟨final,_,run,cpu,.cpu cpu (.zero _ world),same,?_,?_,pending,common,?_,memory,segments,?_,
    resumed.fresh finalQueue finalCursor,keyboard.memory_frame memory⟩
  · rw [ip,entry];rfl
  · rw [regs];rfl
  · intro i byte member;rw [memory];exact data i byte member
  · intro offset;unfold SectorLisp.X86.loadWord;rw [memory,segments]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read180_source_keyboard_event_entry
