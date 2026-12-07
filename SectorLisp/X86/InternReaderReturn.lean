import SectorLisp.X86.InternProcedure
import SectorLisp.X86.ReaderProcedurePost

namespace SectorLisp.X86

/-- The actual DI/CX extent determines BP's count, including the terminating
NUL. The modular word subtraction is justified by the represented scratch
extent and its original finite count bound. -/
theorem intern_reader_cache {before : State} {scratch : Nat} {token : List Byte}
    (start : (before.regs .cx).toNat=scratch)
    (finish : (before.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) :
    before.regs .di-before.regs .cx+1=BitVec.ofNat 16 (token.length+1) := by
  have difference : (before.regs .di-before.regs .cx).toNat=token.length := by
    have bound := (before.regs .di).isLt
    rw [finish] at bound
    simp only [BitVec.toNat_sub,finish,start]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,difference,show (1 : Word).toNat=1 from by decide,BitVec.toNat_ofNat]
  omega

/-- Intern's actual full post refines reader internState, including the same
partial atomic domain, ordered names, pending byte and external world. The
semantic BP count is derived from the input token extent, not assumed of out. -/
theorem intern_reader_post {reader : AssemblyReader.ReaderState} {before out : State}
    {world : BiosWorld} {scratch : Nat} {token : List Byte}
    (rep : AssemblyReaderRep reader before world)
    (start : (before.regs .cx).toNat=scratch)
    (finish : (before.regs .di).toNat=scratch+token.length) (countBound : token.length+1<65536)
    (post : InternProcedurePost reader.eval before out scratch reader.finish token reader.records) :
    ReaderProcedurePost reader (AssemblyReader.internState reader token) before out world
      (.atom (internName token reader.records reader.finish).symbol) := by
  have cache := intern_reader_cache start finish countBound
  have prepared : internPreparedState reader.eval before=(AssemblyReader.internState reader token).eval := by
    change {reader.eval with cache := before.regs .di-before.regs .cx+1}=
      {reader.eval with cache := BitVec.ofNat 16 (token.length+1)}
    rw [cache]
  have evaluation : EvalMemoryRep (AssemblyReader.internState reader token).eval out := by
    rw [←prepared]
    exact post.representation
  have dx := post.registers .dx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pending : readByteReg out .dl=reader.pending := by
    simpa only [readByteReg,byteRegWord,byteRegHigh,dx] using rep.pending
  have represented : AssemblyReaderRep (AssemblyReader.internState reader token) out world :=
    ⟨evaluation,post.scanRep,pending,rep.environment⟩
  exact ⟨represented,post.code,post.result,post.resultBound,post.returned,post.stack,post.segments,
    post.direction,post.interrupt,post.trap,post.callerWords,
    post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Initial Intern189 resources construct the actual full reader-state return.
Existing-name and missing-name paths use the same computed semantic table;
conditional initial append RAM resources apply only to missing spellings. -/
theorem intern_reader_execution {reader : AssemblyReader.ReaderState} {before : State}
    {world : BiosWorld} {scratch : Nat} {token : List Byte}
    (rep : AssemblyReaderRep reader before world) (tokenRep : ScratchTokenRep before scratch token)
    (nonempty : token≠[]) (start : (before.regs .cx).toNat=scratch)
    (finish : (before.regs .di).toNat=scratch+token.length) (countBound : token.length+1<65536)
    (code : RuntimeCodeLoaded before) (entry : before.ip=189)
    (es : before.segments .es=0x7c0) (forward : before.flags.direction=false)
    (zero : readByteReg before .bh=0) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(before.regs .sp).toNat-2 ∨ (before.regs .sp).toNat≤scratch)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-2)
    (appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval before scratch reader.finish token) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world world [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) before out world
        (.atom (internName token reader.records reader.finish).symbol) := by
  obtain ⟨count,out,steps,bios,post,allActual⟩ := intern_procedure_execution rep.evaluation tokenRep rep.symbols
    nonempty start finish countBound code entry es forward zero cs ss lower upper fields tokenSeparate tableSeparate appendResources world
  exact ⟨count,out,steps,bios,intern_reader_post rep start finish countBound post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_reader_cache
#print axioms SectorLisp.X86.intern_reader_post
#print axioms SectorLisp.X86.intern_reader_execution
