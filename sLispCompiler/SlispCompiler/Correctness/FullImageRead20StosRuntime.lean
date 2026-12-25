import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageGcRamEpoch
import SlispCompiler.Correctness.FullImageNativeEventReady
import SectorLisp.Intel8086.StringBus
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual AA STOSB: RAM opcode, frozen ES:DI/AL write, CPU cycle and retirement.
Aided by Muse Spark and Codex. -/
def fullImageRead20StosAddress (st : ArchitecturalState) : Address := StringData.destinationTarget st
def fullImageRead20StosValue (st : ArchitecturalState) : Byte := SectorLisp.X86.readByteReg st .al
def fullImageRead20StosWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.storeByte st.memory (fullImageRead20StosAddress st) (fullImageRead20StosValue st)
def fullImageRead20StosBeat (st : ArchitecturalState) : BusAccess.Beat :=
  .writeByte (.memory (fullImageRead20StosAddress st)) (fullImageRead20StosValue st)
def fullImageRead20StosArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.stosbData st) 1
def fullImageRead20StosDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.string .stos .byte,
  formValid:=by decide,length:=1,remaining:=[] }
theorem fullImage_read20_stos_decode : decode [0xaa]=.ok fullImageRead20StosDecoded := rfl
theorem fullImage_read20_stos_finish (st : ArchitecturalState) (forward : st.flags.direction=false) :
    StringData.finishIteration .stos .byte (OperandBus.refresh OperandBus.ramPlatform st (fullImageRead20StosWorld st))
      (readAccumulator .byte st) 0=SectorLisp.X86.stosbData st := by
  simp [StringData.finishIteration,StringData.updateIndices,StringData.nextIndex,StringData.elementSize,
    OperandBus.refresh,OperandBus.ramPlatform,fullImageRead20StosWorld,fullImageRead20StosAddress,fullImageRead20StosValue,
    StringData.destinationTarget,SectorLisp.X86.stosbData,SectorLisp.X86.stringDelta,
    SectorLisp.X86.setReg,SectorLisp.X86.setMemory,forward]
theorem fullImage_read20_stos_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState)
    (forward : st.flags.direction=false) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageRead20StosDecoded.instruction
      st st.memory [fullImageRead20StosBeat st] (fullImageRead20StosArch st) (fullImageRead20StosWorld st) := by
  have write : OperandBus.Write OperandBus.ramPlatform st (width:=.byte) (.memory (fullImageRead20StosAddress st))
      (readAccumulator .byte st) st.memory [fullImageRead20StosBeat st]
      (OperandBus.refresh OperandBus.ramPlatform st (fullImageRead20StosWorld st)) (fullImageRead20StosWorld st) :=
    OperandBus.Write.byteMemory _ _ _ _ (BusAccess.RamStep.writeByte _ _ _)
  have body := StringBus.Iteration.stos (selected:=none) .byte st _ st.memory (fullImageRead20StosWorld st) [fullImageRead20StosBeat st] write
  rw [fullImage_read20_stos_finish st forward] at body
  exact ExecutionData.Action.stringSingle .stos .byte st (SectorLisp.X86.stosbData st) st.memory (fullImageRead20StosWorld st) _ body
theorem fullImage_read20_stos_arch (st : ArchitecturalState) :
    fullImageRead20StosArch st=SectorLisp.X86.RuntimeCore.execute false (.base (.base .stosb)) 1 st := rfl
def fullImageRead20StosParsed (machine : Machine) (fresh : machine.prefetch.bytes=[])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine)=0xaa) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events:=fullImageFreshOpcodeEvents machine 0xaa,bytes:=[0xaa],decoded:=fullImageRead20StosDecoded,
  actualParse:=fullImage_read20_stos_decode,exhausted:=rfl,read:=fullImage_fresh_opcode_read machine 0xaa fresh opcode owner }
def fullImageRead20StosData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform
    (ExecutionPhases.begin {before.bus with machine:=fullImageRetFreshConsumed before.bus.machine} before.bus.machine.arch.memory []).bus
    (fullImageRead20StosWorld before.bus.machine.arch),fullImageRead20StosWorld before.bus.machine.arch⟩
def fullImageRead20StosRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead20StosDecoded.instruction before.bus.machine
    (fullImageRead20StosData before) (fullImageRead20StosArch before.bus.machine.arch)
def fullImageRead20StosReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20StosRetired profiles before) before.inputs
theorem fullImage_read20_stos_event_step {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes=[])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xaa)
    (ready : FullImageNativeEventReady before before) (platform : environment.platform=OperandBus.ramPlatform)
    (forward : before.bus.machine.arch.flags.direction=false) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xaa)
        [.control .busCycleStarted,.response (fullImageRead20StosBeat before.bus.machine.arch)]
        [fullImageRead20StosBeat before.bus.machine.arch] before.inputs))
      (.ordinary (fullImageRead20StosReturned profiles before)) := by
  let parsed := fullImageRead20StosParsed before.bus.machine fresh opcode ready.owner
  let started := ExecutionPhases.begin {before.bus with machine:=fullImageRetFreshConsumed before.bus.machine}
    before.bus.machine.arch.memory []
  have dataGrant : BusControl.grantDecision started.bus before.inputs.hold=none := by
    simpa [started,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using ready.noGrant
  have epoch := fullImageGcRam_epoch_one (before:=started) (inputs:=before.inputs) rfl ready.noReset ready.owner ready.idle dataGrant
    (BusAccess.RamStep.writeByte before.bus.machine.arch.memory (fullImageRead20StosAddress before.bus.machine.arch) (fullImageRead20StosValue before.bus.machine.arch))
  have instruction : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [.control .busCycleStarted,.response (fullImageRead20StosBeat before.bus.machine.arch)]
      [fullImageRead20StosBeat before.bus.machine.arch] (fullImageRead20StosRetired profiles before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge
      none [fullImageRead20StosBeat before.bus.machine.arch] (fullImageRead20StosData before) (fullImageRead20StosArch before.bus.machine.arch) rfl epoch
      (fullImage_read20_stos_action profiles before.bus.machine.arch forward)
  have canOperate : InputControl.CanOperate before := by refine ⟨ready.noReset,ready.previousReset,?_⟩;rw [ready.running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageRead20StosRetired profiles before) before.inputs canOperate ready.boundary ready.running ready.decision instruction)
theorem fullImage_read20_stos_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageRead20StosReturned profiles before).bus.machine.arch=fullImageRead20StosArch before.bus.machine.arch ∧
    (fullImageRead20StosReturned profiles before).bus.machine.arch.memory=fullImageRead20StosWorld before.bus.machine.arch ∧
    (fullImageRead20StosReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageRead20StosReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageRead20StosReturned profiles before).world=fullImageRead20StosWorld before.bus.machine.arch ∧
    (fullImageRead20StosReturned profiles before).inputs=before.inputs := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_decode
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_finish
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_action
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_event_step
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_returned_frame
