import SectorLisp.X86.ReaderProcedurePost
import SectorLisp.X86.GetTokenScanBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- One BIOS environment contract usable throughout recursive READ. Each
component still applies only at TokenLoopReady entries. Finite BIOS service
paths are supplied independently of a token, Lisp result or interpreter run;
the preservation component constrains the actual same service paths. -/
structure ReaderFirmwareEnvironment where
  supply : ∀ reader : AssemblyReader.ReaderState,
    TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish
  assumptions : ∀ reader : AssemblyReader.ReaderState,
    TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish

/-- BX is both the fixed cons cdr displacement and the actual BIOS page/color.
The reader refinement keeps one context rather than choosing it per subcall. -/
def readerMachineContext : AssemblyReader.ReaderContext := ⟨0,2⟩

/-- Common routine-entry facts. Stack/heap/name arithmetic and spare RAM are
separate input predicates; this record contains no successful execution/post. -/
structure ReaderMachineEntry (reader : AssemblyReader.ReaderState) (st : State)
    (world : BiosWorld) (address : Word) : Prop where
  representation : AssemblyReaderRep reader st world
  code : RuntimeCodeLoaded st
  entry : st.ip=address
  forward : st.flags.direction=false
  cs : st.segments .cs=0x7c0
  es : st.segments .es=0x7c0
  ss : st.segments .ss=0x7c0
  bx : st.regs .bx=2

/-- Prepared GetObject entry facts produced by the actual scanner. Source
room and the last-token-byte classification are explicit; no branch is chosen. -/
structure ReaderObjectMachineEntry (reader : AssemblyReader.ReaderState) (st : State)
    (world : BiosWorld) (tokenBytes : List Byte) : Prop where
  machine : ReaderMachineEntry reader st world 185
  token : ScratchTokenRep st (32768+4*reader.eval.data.next) tokenBytes
  destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+tokenBytes.length
  classification : readByteReg st .al=40 ↔ tokenBytes=[40]
  sourceRoom : 32768+4*reader.eval.data.next+tokenBytes.length+1<65536

theorem token_reader_context_of_bx {st : State} (bx : st.regs .bx=2) :
    tokenReaderContext st=readerMachineContext := by
  simp [tokenReaderContext,readerMachineContext,readByteReg,byteRegWord,byteRegHigh,bx]

theorem reader_machine_entry_context {reader : AssemblyReader.ReaderState} {st : State}
    {world : BiosWorld} {address : Word} (pre : ReaderMachineEntry reader st world address) :
    tokenReaderContext st=readerMachineContext ∧ readByteReg st .bh=0 := by
  refine ⟨token_reader_context_of_bx pre.bx,?_⟩
  simp [readByteReg,byteRegWord,byteRegHigh,pre.bx]

/-- The general reader post retains the machine control/BX facts needed by
subsequent CALL preparation. It needs no CX preservation and no new firmware
or memory assumption after recursion. -/
theorem reader_procedure_machine_frame {reader output : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {address : Word} {value : Ptr}
    (pre : ReaderMachineEntry reader before world address)
    (post : ReaderProcedurePost reader output before out after value) :
    out.regs .bx=2 ∧ out.flags.direction=false ∧ out.segments .cs=0x7c0 ∧
      out.segments .es=0x7c0 ∧ out.segments .ss=0x7c0 ∧ tokenReaderContext out=readerMachineContext := by
  have bx := post.bx.trans pre.bx
  exact ⟨bx,post.direction.trans pre.forward,(congrFun post.segments .cs).trans pre.cs,
    (congrFun post.segments .es).trans pre.es,(congrFun post.segments .ss).trans pre.ss,
    token_reader_context_of_bx bx⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.token_reader_context_of_bx
#print axioms SectorLisp.X86.reader_machine_entry_context
#print axioms SectorLisp.X86.reader_procedure_machine_frame
