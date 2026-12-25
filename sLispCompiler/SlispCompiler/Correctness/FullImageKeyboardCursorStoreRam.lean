import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
import SlispCompiler.Correctness.FullImageRamWriteWord
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual private keyboard MOV [0100],DI fetch and operand RAM write.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCursorStoreDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .word (.mem ⟨.direct,256,.word⟩) (.operand (.reg .di))
  formValid:=by decide,length:=4,remaining:=[] }

theorem fullImage_keyboard_cursor_store_read (machine : Machine)
    (loaded : FullImageKeyboardQueueCodeLoaded machine.arch)
    (cs : machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=12) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshFourEvenEvents machine 12) [0x89,0x3e,0,1]
      (fullImageFreshFourEvenConsumed machine 12) machine.arch.memory := by
  have byte12 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 12)=0x89 :=
    BitVec.eq_of_toNat_eq (loaded 12 (by decide))
  have byte13 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 13)=0x3e :=
    BitVec.eq_of_toNat_eq (loaded 13 (by decide))
  have byte14 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 14)=0 :=
    BitVec.eq_of_toNat_eq (loaded 14 (by decide))
  have byte15 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 15)=1 :=
    BitVec.eq_of_toNat_eq (loaded 15 (by decide))
  have word12 : fullImageFreshTripleWord machine 12=0x3e89 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 12+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 13 by rfl,byte12,byte13];rfl
  have word14 : fullImageFreshTripleWord machine 14=0x0100 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 14+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 15 by rfl,byte14,byte15];rfl
  have align4 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 12)).aligned=true := by rw [cs];rfl
  have align6 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((12 : Word)+2))).aligned=true := by rw [cs];rfl
  simpa only [show (12 : Word)+2=14 by rfl,word12,word14,show BusAccess.lowByte (0x3e89 : Word)=0x89 by rfl,
    show BusAccess.highByte (0x3e89 : Word)=0x3e by rfl,show BusAccess.lowByte (0x0100 : Word)=0 by rfl,
    show BusAccess.highByte (0x0100 : Word)=1 by rfl] using
    fullImage_fresh_four_even_read machine 12 fresh next owner align4 align6

def fullImageKeyboardCursorStoreAddress (st : ArchitecturalState) : Address := operandAddress st none ⟨.direct,256,.word⟩
def fullImageKeyboardCursorStoreWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageKeyboardCursorStoreAddress st) (st.regs .di)
def fullImageKeyboardCursorStoreBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageKeyboardCursorStoreAddress st) (st.regs .di)
def fullImageKeyboardCursorStoreArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (OperandBus.refresh OperandBus.ramPlatform st (fullImageKeyboardCursorStoreWorld st)) 4

theorem fullImage_keyboard_cursor_store_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageKeyboardCursorStoreDecoded.instruction st st.memory
      (fullImageKeyboardCursorStoreBeats st) (fullImageKeyboardCursorStoreArch st) (fullImageKeyboardCursorStoreWorld st) := by
  have write : OperandBus.Write OperandBus.ramPlatform (OperandBus.refresh OperandBus.ramPlatform st st.memory)
      (OperandBus.freeze st none (.mem ⟨.direct,256,.word⟩ : Operand .word)) (st.regs .di) st.memory
      (fullImageKeyboardCursorStoreBeats st) (OperandBus.refresh OperandBus.ramPlatform st (fullImageKeyboardCursorStoreWorld st))
      (fullImageKeyboardCursorStoreWorld st) :=
    OperandBus.Write.wordMemory _ _ _ _ _ (fullImageRam_writeWord st.memory (fullImageKeyboardCursorStoreAddress st) (st.regs .di))
  simpa only [List.nil_append,fullImageKeyboardCursorStoreDecoded,fullImageKeyboardCursorStoreArch] using ExecutionData.Action.transfer
    (profiles:=profiles) (length:=4) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.mem ⟨.direct,256,.word⟩) (.operand (.reg .di)) (st.regs .di)
      st.memory st.memory (fullImageKeyboardCursorStoreWorld st) [] (fullImageKeyboardCursorStoreBeats st)
      (OperandBus.refresh OperandBus.ramPlatform st (fullImageKeyboardCursorStoreWorld st)) trivial
      (TransferBus.SourceRead.operand (.reg .di : Operand .word) _ _ _ [] (OperandBus.Read.wordRegister .di st.memory)) write)

theorem fullImage_keyboard_cursor_store_arch (st : ArchitecturalState) :
    fullImageKeyboardCursorStoreArch st=SectorLisp.X86.execute (.mov (.memory (SectorLisp.X86.eaOfCode 6 256 true)) (.reg .di)) 4 st := by
  simp [fullImageKeyboardCursorStoreArch,fullImageKeyboardCursorStoreWorld,fullImageKeyboardCursorStoreAddress,
    ExecutionData.advance,ControlFlow.nextIP,OperandBus.refresh,OperandBus.ramPlatform,
    SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.eaOfCode,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_read
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_arch
