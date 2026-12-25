import SectorLisp.Intel8086.StackBus

namespace SectorLisp.Intel8086.CallBus

open BusAccess OperandBus StackBus RegisterTransfer

/-- This module implements the ordered narrative in Intel1979 printed2-44.
It does not assert that prose fixes every silicon aliasing/microcycle corner.
Different source-authority profiles must be separately named and justified. -/
inductive SourceProfile where
  | intel1979Narrative

def profile : SourceProfile := .intel1979Narrative

/-- nextIP comes from the actual decoded instruction length, modulo16 bits.
It is the value saved by CALL, not a desired callee or return endpoint. -/
def decodedNextIP (before : ArchitecturalState) (decoded : Decoded) : Word :=
  before.ip + BitVec.ofNat 16 decoded.length

def prepare (before : ArchitecturalState) (nextIP : Word) : ArchitecturalState :=
  SectorLisp.X86.setIp before nextIP

/-- The pointer location is frozen before any stack write or CS replacement.
The offset and segment WORD VALUES are read only at their narrative stages. -/
def pointerAddress (before : ArchitecturalState) (selected : Option Segment)
    (address : EA16) : Address := operandAddress before selected address

inductive Action {World : Type} (platform : Platform World) (selected : Option Segment)
    (nextIP : Word) : Instruction → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | nearDirect (before pushed : ArchitecturalState) (world after : World)
      (displacement : Word) (beats : List Beat)
      (push : PushWord platform (prepare before nextIP) world nextIP beats pushed after) :
      Action platform selected nextIP (.callNear (.relative displacement)) before world beats
        (SectorLisp.X86.setIp pushed (nextIP + displacement)) after
  | nearIndirect (before pushed : ArchitecturalState) (world written after : World)
      (source : Operand .word) (offset : Word) (writes reads : List Beat)
      (push : PushWord platform (prepare before nextIP) world nextIP writes pushed written)
      (read : OperandBus.Read platform pushed (freeze before selected source)
        offset written reads after) :
      Action platform selected nextIP (.callNear (.indirect source)) before world
        (writes ++ reads) (SectorLisp.X86.setIp (refresh platform pushed after) offset) after
  | farDirect (before first second : ArchitecturalState) (world middle after : World)
      (offset segment : Word) (pushCS pushIP : List Beat)
      (firstPush : PushWord platform (prepare before nextIP) world
        (before.segments .cs) pushCS first middle)
      (secondPush : PushWord platform (movToSegmentData first .cs segment) middle
        nextIP pushIP second after) :
      Action platform selected nextIP (.callFar (.immediate offset segment)) before world
        (pushCS ++ pushIP) (SectorLisp.X86.setIp second offset) after
  | farIndirect (before first second : ArchitecturalState)
      (world csWritten segmentRead ipWritten after : World) (address : EA16)
      (segment offset : Word) (pushCS readSegment pushIP readOffset : List Beat)
      (firstPush : PushWord platform (prepare before nextIP) world
        (before.segments .cs) pushCS first csWritten)
      (segmentResponse : ReadWord platform.bus csWritten
        (.memory (pointerAddress before selected address + 2)) segment readSegment segmentRead)
      (secondPush : PushWord platform
        (movToSegmentData (refresh platform first segmentRead) .cs segment) segmentRead
        nextIP pushIP second ipWritten)
      (offsetResponse : ReadWord platform.bus ipWritten
        (.memory (pointerAddress before selected address)) offset readOffset after) :
      Action platform selected nextIP (.callFar (.indirect address)) before world
        (pushCS ++ readSegment ++ pushIP ++ readOffset)
        (SectorLisp.X86.setIp (refresh platform second after) offset) after

/-- Only this boundary supplies nextIP; an arbitrary expected target is not
an input. Selected segment/prefix assessment remains the decoder/controller's
explicit responsibility. Bus timing, queue flushing and recognition are not
silently replaced by this ordered architectural data relation. -/
def OfDecoded {World : Type} (platform : Platform World) (selected : Option Segment)
    (decoded : Decoded) (before : ArchitecturalState) (world : World)
    (beats : List Beat) (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action platform selected (decodedNextIP before decoded) decoded.instruction
    before world beats after finalWorld

/-- CALL SP therefore reads the actual decremented register through
OperandBus.Read's wordRegister constructor, after the return-IP bus write. -/
theorem push_sp {World : Type} {platform : Platform World}
    {before pushed : ArchitecturalState} {world after : World}
    {value : Word} {beats : List Beat}
    (push : PushWord platform before world value beats pushed after) :
    pushed.regs .sp = before.regs .sp - 2 := by
  cases push
  rfl

end SectorLisp.Intel8086.CallBus

#print axioms SectorLisp.Intel8086.CallBus.push_sp
