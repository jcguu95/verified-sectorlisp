import SlispCompiler.Correctness.FullImageRamReadWord
import SlispCompiler.Correctness.FullImageFreshGcRecursivePost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFreshPushEA : EA16 := ⟨.bxdi,0,.none⟩

def fullImageGcFreshPushAddress (st : ArchitecturalState) : Address :=
  operandAddress st none fullImageGcFreshPushEA

def fullImageGcFreshPushValue (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageGcFreshPushAddress st)

def fullImageGcFreshPushWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory
    (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
    (fullImageGcFreshPushValue st)

def fullImageGcFreshPushReads (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageGcFreshPushAddress st)

def fullImageGcFreshPushWrites (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
    (fullImageGcFreshPushValue st)

/-- The frozen original BX+DI source is read before the decremented-SP write.
Both effects follow actual RAM, rather than a supplied saved cdr. -/
theorem fullImageGc_fresh_push_action (profiles : ExecutionData.Profiles)
    (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (.push (.mem fullImageGcFreshPushEA)) st st.memory
      (fullImageGcFreshPushReads st ++ fullImageGcFreshPushWrites st)
      (gcFresh308After st) (fullImageGcFreshPushWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageGcFreshPushWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform
      (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.mem fullImageGcFreshPushEA : Operand .word))
      (fullImageGcFreshPushValue st) st.memory (fullImageGcFreshPushReads st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _
      (fullImageRam_readWord st.memory (fullImageGcFreshPushAddress st))
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory
      (fullImageGcFreshPushValue st) (fullImageGcFreshPushWrites st) out
      (fullImageGcFreshPushWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory
        (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
        (fullImageGcFreshPushValue st))
  have data := StackBus.PushOperand.apply st out st.memory st.memory
    (fullImageGcFreshPushWorld st) (.mem fullImageGcFreshPushEA)
    (fullImageGcFreshPushValue st) (fullImageGcFreshPushReads st)
    (fullImageGcFreshPushWrites st) read push
  simpa [ExecutionData.advance,ControlFlow.nextIP,gcFresh308After,gcFresh308Instruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,
    fullImageGcFreshPushWorld,fullImageGcFreshPushValue,fullImageGcFreshPushAddress,
    fullImageGcFreshPushEA,operandAddress,effectiveOffset,EA16.defaultSegment,
    SectorLisp.X86.readOperand,SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,
    SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 2) _ _ _ _ _ _ data)

/-- One actual epoch witness contains every operand-read cycle followed by
every stack-write cycle, including odd-address splits. -/
theorem fullImageGc_fresh_push_epoch {before : ExecutionPhases.State Memory}
    {inputs : Inputs} (phase : before.phase = .data)
    (noReset : inputs.reset = false) (owner : before.bus.machine.busOwner = .cpu)
    (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageGcFreshPushReads before.bus.machine.arch) ++
       fullImageGcReadEpochEvents (fullImageGcFreshPushWrites before.bus.machine.arch))
      (fullImageGcFreshPushReads before.bus.machine.arch ++
       fullImageGcFreshPushWrites before.bus.machine.arch)
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus
        (fullImageGcFreshPushWorld before.bus.machine.arch),
        fullImageGcFreshPushWorld before.bus.machine.arch⟩ inputs := by
  have read := fullImageRam_read_epoch
    (fullImageGcFreshPushAddress before.bus.machine.arch)
    phase noReset owner idle noGrant coherent
  have write := fullImageRam_write_epoch
    (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss)
      (before.bus.machine.arch.regs .sp-2))
    (fullImageGcFreshPushValue before.bus.machine.arch)
    phase noReset owner idle noGrant
  rw [coherent] at write
  exact fullImageGcEpoch_append read write

/-- The pushed value is the source cell's cdr, derived from the staged
representation and frozen BX+DI address. -/
theorem FullImageGcRecursiveFreshPre.push_value
    {image : Image} {st : ArchitecturalState} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    fullImageGcFreshPushValue st = SectorLisp.X86.encodePtr cdr := by
  have fields : SectorLisp.X86.MachineCell st (SectorLisp.X86.encodeCell a)
      (SectorLisp.X86.encodePtr car) (SectorLisp.X86.encodePtr cdr) := by
    simpa only [if_pos pre.inSource] using pre.staged.encoded a car cdr pre.source
  change SectorLisp.X86.read16 st.memory
    (SectorLisp.X86.physical (st.segments .ds) (st.regs .bx+st.regs .di+0)) = _
  rw [pre.bx,pre.rootWord]
  have zero : (2 : Word)+SectorLisp.X86.encodeCell a+0 =
      (2 : Word)+SectorLisp.X86.encodeCell a := by simp
  rw [zero,BitVec.add_comm]
  exact fields.2

theorem FullImageGcRecursiveFreshPre.push_saved_cdr
    {image : Image} {st : ArchitecturalState} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    SectorLisp.X86.loadWord (gcFresh308After st) .ss
      ((gcFresh308After st).regs .sp) = SectorLisp.X86.encodePtr cdr := by
  change SectorLisp.X86.read16 (fullImageGcFreshPushWorld st)
    (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)) = _
  rw [fullImageGcFreshPushWorld,SectorLisp.X86.write16_at,pre.push_value]

end SlispCompiler.Correctness
