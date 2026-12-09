import SectorLisp.AssemblyEval
import SectorLisp.X86.SymbolRep

namespace SectorLisp.AssemblyPrinter

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- BX's two request bytes are explicit. Machine refinement must establish
these bytes and the independent firmware preservation contract at each call. -/
structure PrintContext where
  page : Byte
  color : Byte

/-- PRINT's observable register pair. In particular AX is a raw return word;
it is not normalized to NIL after printing. -/
structure PrintRegisters where
  ax : Word
  dx : Word
  deriving DecidableEq, Repr

/-- Semantic counterpart of writing AL while retaining AH. The bridge to
writeByteReg is a separate machine obligation, not assumed here. -/
def replaceLow (word : Word) (byte : Byte) : Word :=
  BitVec.ofNat 16 (256*(word.toNat/256)+byte.toNat)

def characterRequests (context : PrintContext) (byte : Byte) : List TeletypeRequest :=
  if byte=BitVec.ofNat 8 13 then
    [⟨byte,context.page,context.color⟩,
     ⟨BitVec.ofNat 8 10,context.page,context.color⟩]
  else [⟨byte,context.page,context.color⟩]

/-- MOV AH,0Eh, service(s), XCHG DX,AX. The independent PutChar ABI preserves
registers through each service. CR takes the pinned XOR-7 loop to LF before
the single final XCHG, so the returned AX is still the original DX. -/
def putCharacter (registers : PrintRegisters) (byte : Byte) : PrintRegisters :=
  ⟨registers.dx,BitVec.ofNat 16
    (0x0e00+(if byte=BitVec.ofNat 8 13 then 10 else byte.toNat))⟩

/-- The final LODSB reads the terminating NUL and clears AL only. -/
def nameRegisters : List Byte → PrintRegisters → PrintRegisters
  | [],registers => {registers with ax := replaceLow registers.ax 0}
  | byte::rest,registers => nameRegisters rest (putCharacter registers byte)

def nameRequests (context : PrintContext) (name : List Byte) : List TeletypeRequest :=
  name.flatMap (characterRequests context)

mutual
  /-- Finite PrintObject170 semantics. Atom names are actual offset-labelled,
nonzero byte strings; list cells use the existing heap view. No termination
claim is made for a cyclic value with no finite derivation. -/
  inductive PrintObject (context : PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : SymbolNames) :
      Ptr → PrintRegisters → PrintRegisters → List TeletypeRequest → Prop where
    | atom {offset name registers} : names offset=some name →
        (∀ byte ∈ name, byte ≠ 0) →
        PrintObject context semantic names (.atom offset) registers
          (nameRegisters name registers) (nameRequests context name)
    | cons {address registers out requests} :
        PrintList context semantic names address (BitVec.ofNat 8 40) registers out requests →
        PrintObject context semantic names (.cell address) registers out requests

  /-- PrintList124 saves CDR before the recursive head call. A negative tail
re-enters this loop with space; NIL closes directly; another atom emits byte
249 and prints that tail before closing. Intermediate MOV AL instructions
are absorbed by putCharacter, which overwrites AH/AL before its service. -/
  inductive PrintList (context : PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : SymbolNames) :
      Nat → Byte → PrintRegisters → PrintRegisters → List TeletypeRequest → Prop where
    | proper {address head marker registers middle headRequests} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom 0) →
        PrintObject context semantic names head (putCharacter registers marker) middle headRequests →
        PrintList context semantic names address marker registers
          (putCharacter middle (BitVec.ofNat 8 41))
          (characterRequests context marker ++ headRequests ++
            characterRequests context (BitVec.ofNat 8 41))
    | cons {address head tailAddress marker registers middle out headRequests tailRequests} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.cell tailAddress) →
        PrintObject context semantic names head (putCharacter registers marker) middle headRequests →
        PrintList context semantic names tailAddress (BitVec.ofNat 8 32) middle out tailRequests →
        PrintList context semantic names address marker registers out
          (characterRequests context marker ++ headRequests ++ tailRequests)
    | dotted {address head tailOffset marker registers middle tailOut headRequests tailRequests} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom tailOffset) → tailOffset ≠ 0 →
        PrintObject context semantic names head (putCharacter registers marker) middle headRequests →
        PrintObject context semantic names (.atom tailOffset)
          (putCharacter middle (BitVec.ofNat 8 249)) tailOut tailRequests →
        PrintList context semantic names address marker registers
          (putCharacter tailOut (BitVec.ofNat 8 41))
          (characterRequests context marker ++ headRequests ++
            characterRequests context (BitVec.ofNat 8 249) ++ tailRequests ++
            characterRequests context (BitVec.ofNat 8 41))
end

/-- The original argument marker selects the initial CR. The unconditional
first-argument fetch belongs to Apply's caller, even for a NIL marker. -/
inductive PrintArguments (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) :
    Ptr → Ptr → PrintRegisters → PrintRegisters → List TeletypeRequest → Prop where
  | empty {first registers out requests} :
      PrintObject context semantic names first
        (putCharacter registers (BitVec.ofNat 8 13)) out requests →
      PrintArguments context semantic names (.atom 0) first registers out
        (characterRequests context (BitVec.ofNat 8 13) ++ requests)
  | nonempty {arguments first registers out requests} : arguments ≠ .atom 0 →
      PrintObject context semantic names first registers out requests →
      PrintArguments context semantic names arguments first registers out requests

def printedState (semantic : AssemblyLisp.EvalState) (requests : List TeletypeRequest) :
    AssemblyLisp.EvalState :=
  {semantic with world := {semantic.world with
    teletype := semantic.world.teletype ++ requests}}

/-- Concrete finite primitive semantics for the pinned PRINT branch. Under
its chosen PutChar ABI BP, heap, atomic fields and keyboard queue are kept.
The final typed result must encode the raw AX, including non-NIL words.
Machine realization of this relation remains a separate proof obligation. -/
def PrintBuiltin (context : PrintContext) (names : SymbolNames)
    (semantic : AssemblyLisp.EvalState) (arguments first environment : Ptr)
    (out : AssemblyLisp.EvalState) (result : Ptr) (events : List BiosEvent) : Prop :=
  ∃ registers requests,
    PrintArguments context semantic names arguments first
      ⟨BitVec.ofNat 16 28,encodePtr environment⟩ registers requests ∧
    registers.ax=encodePtr result ∧ PtrInHeap semantic.data.next result ∧
    out=printedState semantic requests ∧ events=requests.map BiosEvent.teletype

/-- Both PutChar routes return the pre-call DX, including the CR/LF route. -/
theorem put_character_return (registers : PrintRegisters) (byte : Byte) :
    (putCharacter registers byte).ax=registers.dx := rfl

/-- The EQ byte string leaves AH=0Eh and clears AL at its NUL terminator,
independently of both incoming raw registers. -/
theorem name_eq_return (registers : PrintRegisters) :
    (nameRegisters [BitVec.ofNat 8 69,BitVec.ofNat 8 81] registers).ax=
      BitVec.ofNat 16 0x0e00 := by
  simp only [nameRegisters,putCharacter,replaceLow]
  decide

theorem name_eq_not_nil (registers : PrintRegisters) :
    (nameRegisters [BitVec.ofNat 8 69,BitVec.ofNat 8 81] registers).ax ≠ encodePtr (.atom 0) := by
  rw [name_eq_return]
  decide

/-- A successful primitive derivation changes only the teletype history.
Raw AX is carried by the returned pointer, outside EvalState. -/
theorem print_builtin_frame {context : PrintContext} {names : SymbolNames}
    {semantic out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent}
    (run : PrintBuiltin context names semantic arguments first environment out result events) :
    out.data=semantic.data ∧ out.atomicFields=semantic.atomicFields ∧
      out.cache=semantic.cache ∧ out.world.keys=semantic.world.keys := by
  rcases run with ⟨registers,requests,execution,returned,bounded,equal,eventEq⟩
  subst out
  exact ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.AssemblyPrinter

#print axioms SectorLisp.AssemblyPrinter.put_character_return
#print axioms SectorLisp.AssemblyPrinter.name_eq_return
#print axioms SectorLisp.AssemblyPrinter.name_eq_not_nil
#print axioms SectorLisp.AssemblyPrinter.print_builtin_frame
