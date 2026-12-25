import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
import SlispCompiler.Correctness.FullImageNativeRamMovAction
import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual private keyboard MOV AX,[DI] fetch and operand RAM read.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardKeyReadDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .word (.reg .ax) (.operand (.mem ⟨.di,0,.none⟩))
  formValid:=by decide,length:=2,remaining:=[] }

theorem fullImage_keyboard_key_read_read (machine : Machine)
    (loaded : FullImageKeyboardQueueCodeLoaded machine.arch)
    (cs : machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=8) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshTwoEvents true machine 8) [0x8b,0x05]
      (fullImageFreshTwoConsumed machine 8) machine.arch.memory := by
  have byte8 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 8)=0x8b :=
    BitVec.eq_of_toNat_eq (loaded 8 (by decide))
  have byte9 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 9)=0x05 :=
    BitVec.eq_of_toNat_eq (loaded 9 (by decide))
  have word8 : fullImageFreshTripleWord machine 8=0x058b := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 8+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 9 by rfl,byte8,byte9];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 8)).aligned=true := by rw [cs];rfl
  simpa only [word8,show BusAccess.lowByte (0x058b : Word)=0x8b by rfl,show BusAccess.highByte (0x058b : Word)=0x05 by rfl] using
    fullImage_fresh_two_read true machine 8 fresh next owner aligned

def fullImageKeyboardKeyReadAddress (st : ArchitecturalState) : Address := operandAddress st none ⟨.di,0,.none⟩
def fullImageKeyboardKeyReadValue (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageKeyboardKeyReadAddress st)
def fullImageKeyboardKeyReadBeats (st : ArchitecturalState) : List BusAccess.Beat := fullImageRamReadBeats st.memory (fullImageKeyboardKeyReadAddress st)
def fullImageKeyboardKeyReadArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .ax (fullImageKeyboardKeyReadValue st)) 2

theorem fullImage_keyboard_key_read_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageKeyboardKeyReadDecoded.instruction st st.memory
      (fullImageKeyboardKeyReadBeats st) (fullImageKeyboardKeyReadArch st) st.memory := by
  let out := SectorLisp.X86.setReg st .ax (fullImageKeyboardKeyReadValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem ⟨.di,0,.none⟩ : Operand .word))
      (fullImageKeyboardKeyReadValue st) st.memory (fullImageKeyboardKeyReadBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageKeyboardKeyReadAddress st))
  simpa only [List.append_nil,fullImageKeyboardKeyReadDecoded,fullImageKeyboardKeyReadArch,out] using ExecutionData.Action.transfer
    (profiles:=profiles) (length:=2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .ax) (.operand (.mem ⟨.di,0,.none⟩))
      (fullImageKeyboardKeyReadValue st) st.memory st.memory st.memory (fullImageKeyboardKeyReadBeats st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister .ax (fullImageKeyboardKeyReadValue st) st.memory))

theorem fullImage_keyboard_key_read_arch (st : ArchitecturalState) :
    fullImageKeyboardKeyReadArch st=SectorLisp.X86.execute (.mov (.reg .ax) (.memory (SectorLisp.X86.eaOfCode 5 0 false))) 2 st := by
  simp [fullImageKeyboardKeyReadArch,fullImageKeyboardKeyReadValue,fullImageKeyboardKeyReadAddress,
    ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.eaOfCode,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_read
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_arch
