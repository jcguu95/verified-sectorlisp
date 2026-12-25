import SlispCompiler.Correctness.FullImageNativeEventReady
import SectorLisp.X86.PutLf

/- Actual byte XOR AL,7; the logical AF choice is independent.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageXorAlDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .xor .byte (.reg .al) (.immediate 7)
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageXorAlInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.xorByteImmediate .al 7)
def fullImageXorAlArch (auxiliary : Bool) (before : ArchitecturalState) :=
  ExecutionData.advance before (SectorLisp.X86.writeByteReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .byte .xor (SectorLisp.X86.readByteReg before .al) 7 before.flags auxiliary))
    .al (SectorLisp.X86.readByteReg before .al ^^^ 7)) 2

theorem fullImage_xor_al_flags (left right : Byte) (old : Flags) (auxiliary : Bool) :
    Arithmetic.aluFlags .byte .xor left right old auxiliary=SectorLisp.X86.byteLogicFlags (left ^^^ right) old auxiliary := by
  simp [Arithmetic.aluFlags,Arithmetic.aluResult,Arithmetic.logicFlags,Arithmetic.modulus,Width.bits,
    Arithmetic.lowByteParity,SectorLisp.X86.byteLogicFlags,SectorLisp.X86.evenByteParity]
  exact ⟨rfl,rfl,rfl⟩

theorem fullImage_xor_al_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageXorAlArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageXorAlInstruction 2 before := by
  have flags := fullImage_xor_al_flags (SectorLisp.X86.readByteReg before .al) (7 : Byte) before.flags auxiliary
  have lifted := congrArg (fun flags : Flags => ExecutionData.advance before
    (SectorLisp.X86.writeByteReg (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory flags)
      .al (SectorLisp.X86.readByteReg before .al ^^^ (7 : Byte))) 2) flags
  exact lifted.trans (by rfl)

theorem fullImage_xor_al_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageXorAlDecoded.instruction
      before before.memory [] (fullImageXorAlArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.aluWrite .xor .byte (.reg .al) (.immediate 7) before _
    before.memory before.memory before.memory before.memory (SectorLisp.X86.readByteReg before .al) 7 [] [] [] auxiliary rfl
    (OperandBus.Read.byteRegister .al before.memory)
    (ArithmeticBus.ReadSource.immediate (width:=.byte) 7 before.memory)
    (OperandBus.Write.byteRegister .al _ before.memory)
end SlispCompiler.Correctness
