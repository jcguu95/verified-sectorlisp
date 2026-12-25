import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
import SlispCompiler.Correctness.FullImageNativeRamMovAction
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual private keyboard MOV DI,[0100] fetch and operand RAM read.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCursorDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .word (.reg .di) (.operand (.mem ⟨.direct,256,.word⟩))
  formValid:=by decide,length:=4,remaining:=[] }

theorem fullImage_keyboard_cursor_read (machine : Machine)
    (loaded : FullImageKeyboardQueueCodeLoaded machine.arch)
    (cs : machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=4) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshFourEvenEvents machine 4) [0x8b,0x3e,0,1]
      (fullImageFreshFourEvenConsumed machine 4) machine.arch.memory := by
  have byte4 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 4)=0x8b :=
    BitVec.eq_of_toNat_eq (loaded 4 (by decide))
  have byte5 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 5)=0x3e :=
    BitVec.eq_of_toNat_eq (loaded 5 (by decide))
  have byte6 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 6)=0 :=
    BitVec.eq_of_toNat_eq (loaded 6 (by decide))
  have byte7 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 7)=1 :=
    BitVec.eq_of_toNat_eq (loaded 7 (by decide))
  have word4 : fullImageFreshTripleWord machine 4=0x3e8b := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 4+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 5 by rfl,byte4,byte5];rfl
  have word6 : fullImageFreshTripleWord machine 6=0x0100 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 6+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 7 by rfl,byte6,byte7];rfl
  have align4 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 4)).aligned=true := by rw [cs];rfl
  have align6 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((4 : Word)+2))).aligned=true := by rw [cs];rfl
  simpa only [show (4 : Word)+2=6 by rfl,word4,word6,show BusAccess.lowByte (0x3e8b : Word)=0x8b by rfl,
    show BusAccess.highByte (0x3e8b : Word)=0x3e by rfl,show BusAccess.lowByte (0x0100 : Word)=0 by rfl,
    show BusAccess.highByte (0x0100 : Word)=1 by rfl] using
    fullImage_fresh_four_even_read machine 4 fresh next owner align4 align6

def fullImageKeyboardCursorAddress (st : ArchitecturalState) : Address := operandAddress st none ⟨.direct,256,.word⟩
def fullImageKeyboardCursorValue (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageKeyboardCursorAddress st)
def fullImageKeyboardCursorBeats (st : ArchitecturalState) : List BusAccess.Beat := fullImageRamReadBeats st.memory (fullImageKeyboardCursorAddress st)
def fullImageKeyboardCursorArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .di (fullImageKeyboardCursorValue st)) 4

theorem fullImage_keyboard_cursor_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageKeyboardCursorDecoded.instruction st st.memory
      (fullImageKeyboardCursorBeats st) (fullImageKeyboardCursorArch st) st.memory := by
  let out := SectorLisp.X86.setReg st .di (fullImageKeyboardCursorValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem ⟨.direct,256,.word⟩ : Operand .word))
      (fullImageKeyboardCursorValue st) st.memory (fullImageKeyboardCursorBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageKeyboardCursorAddress st))
  simpa only [List.append_nil,fullImageKeyboardCursorDecoded,fullImageKeyboardCursorArch,out] using ExecutionData.Action.transfer
    (profiles:=profiles) (length:=4) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .di) (.operand (.mem ⟨.direct,256,.word⟩))
      (fullImageKeyboardCursorValue st) st.memory st.memory st.memory (fullImageKeyboardCursorBeats st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister .di (fullImageKeyboardCursorValue st) st.memory))

theorem fullImage_keyboard_cursor_arch (st : ArchitecturalState) :
    fullImageKeyboardCursorArch st=fullImageKeyboardCursor st := by
  simp [fullImageKeyboardCursorArch,fullImageKeyboardCursorValue,fullImageKeyboardCursorAddress,fullImageKeyboardCursor,
    ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.eaOfCode,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_read
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_arch
