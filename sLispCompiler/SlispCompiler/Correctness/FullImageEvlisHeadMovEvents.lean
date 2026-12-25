import SlispCompiler.Correctness.FullImageEvlisHeadMovParse
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvlisHeadMovData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageGcPairConsumed before.bus.machine 230 0xe805} before.bus.machine.arch.memory []
def fullImageEvlisHeadMovRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvlisHeadMovDecoded.instruction before.bus.machine
    (fullImageEvlisHeadMovData before) (fullImageEvlisHeadMovArch before.bus.machine.arch)
def fullImageEvlisHeadMovReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvlisHeadMovRetired profiles before) before.inputs

theorem fullImage_evlis_head_mov_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageEvlisHeadMovReturned profiles before).bus.machine.arch=fullImageEvlisHeadMovArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageEvlisHeadMovDecoded.instruction before.bus.machine
    {(fullImageEvlisHeadMovData before).bus.machine with arch:=fullImageEvlisHeadMovArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_evlis_head_mov_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=229) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageEvlisHeadMovArch st) := by
  have window := fullCompile_evlisPrelude_originalWindow compiled runtime
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) 229)=0x8b := by rw [cs];exact window 2 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) 230)=0x05 := by rw [cs];exact window 3 (by decide)
  have fetched : (SectorLisp.X86.fetch st).take 2=[139,5] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    change [((st.memory (SectorLisp.X86.physical (st.segments .cs) 229)).toNat),((st.memory (SectorLisp.X86.physical (st.segments .cs) 230)).toNat)]=[139,5]
    rw [byte0,byte1];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([139,5]++(SectorLisp.X86.fetch st).drop 2)=
      some (.base (.base (.base (.core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))),2) := rfl
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  refine ⟨false,?_⟩
  simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]
  simp [fullImageEvlisHeadMovArch,fullImageEvlisHeadMovValue,fullImageEvlisHeadMovAddress,fullImageEvlisHeadMovEA,
    ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]

/-- Real DS:DI value read follows the original391 opcode. the actual operand bus supplies RAM and retirement keeps it. -/
theorem fullCompile_evlis_head_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x8b 229 230) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 230 0x8b 0xe805)
        (fullImageGcReadEpochEvents (fullImageEvlisHeadMovBeats before.bus.machine.arch))
        (fullImageEvlisHeadMovBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvlisHeadMovReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvlisHeadMovReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_evlis_head_mov_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have grant : BusControl.grantDecision (fullImageEvlisHeadMovData before).bus before.inputs.hold=none := by
    simpa [fullImageEvlisHeadMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageEvlisHeadMovData before)
    (fullImageEvlisHeadMovAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvlisHeadMovBeats before.bus.machine.arch))
      (fullImageEvlisHeadMovBeats before.bus.machine.arch) (fullImageEvlisHeadMovRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageEvlisHeadMovData before) (fullImageEvlisHeadMovArch before.bus.machine.arch) rfl history
      (fullImage_evlis_head_mov_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageEvlisHeadMovReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvlisHeadMovRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvlisHeadMovReturned profiles before).bus.machine.arch := by
    rw [fullImage_evlis_head_mov_returned_arch]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift
      (fullCompile_evlis_head_mov_cpu compiled runtime cs quiet.entry)
  exact ⟨run,core⟩

end SlispCompiler.Correctness
