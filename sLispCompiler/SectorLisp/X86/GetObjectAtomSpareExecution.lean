import SectorLisp.X86.InternReaderSpareExecution
import SectorLisp.X86.GetObjectFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual CMP/JE dispatch changes no memory or segment, so it preserves the
original spare-name interval on both branches. -/
theorem get_object_dispatch_spare_bytes {before middle : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes before frontier limit) (frame : GetObjectDispatchPost before middle) :
    ReaderSpareBytes middle frontier limit := by
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  rw [frame.memory,frame.segments]
  exact spare.bytes offset above below

/-- A general reader return through the actual read-only dispatch has the
same original caller word, SP and frame. This transports the post without
requiring CX preservation, so it also supports later allocating branches. -/
theorem get_object_dispatch_reader_post {input output : AssemblyReader.ReaderState}
    {before middle out : State} {after : BiosWorld} {value : Ptr}
    (frame : GetObjectDispatchPost before middle)
    (post : ReaderProcedurePost input output middle out after value) :
    ReaderProcedurePost input output before out after value := by
  have loadFrame : ∀ offset : Word, loadWord middle .ss offset=loadWord before .ss offset := by
    intro offset
    simp only [loadWord,frame.memory,frame.segments]
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned,frame.registers]
    exact loadFrame _
  have stack : out.regs .sp=before.regs .sp+2 := by rw [post.stack,frame.registers]
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above below
    exact (post.caller offset (by simpa only [frame.registers] using above) below).trans (loadFrame offset)
  exact ⟨post.representation,post.code,post.result,post.resultBound,returned,stack,
    post.segments.trans frame.segments,post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,
    post.trap.trans frame.trap,caller,post.bx.trans (congrFun frame.registers .bx)⟩

/-- Prepared atomic GetObject185 constructs actual CMP/JE and Intern execution
from semantic resource bounds and original spare RAM. It returns the computed
atom/common reader post and the remaining spare interval, with no recursive
run/post input. Actual scanner token/AL/DI relations remain caller facts. -/
theorem get_object_atom_spare_resource_execution {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {st : State} {world : BiosWorld}
    {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg st .al=40 ↔ token=[40]) (notOpening : token≠[40])
    (code : RuntimeCodeLoaded st) (entry : st.ip=185) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count st out ∧ BiosExecution count st out world world [] ∧
      AssemblyReader.ReadObject context token reader (AssemblyReader.internState reader token)
        (.atom (internName token reader.records reader.finish).symbol) [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out world
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit := by
  have dispatch := get_object_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have notByte : ¬readByteReg st .al=BitVec.ofNat 8 40 := fun actual => notOpening (classification.mp actual)
  have internEntry : (getObjectDispatch st).ip=189 := by simpa only [if_neg notByte] using frame.entry
  have actualResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      ((getObjectDispatch st).regs .sp).toNat budget := by simpa only [frame.registers] using resources
  have actualRep : AssemblyReaderRep reader (getObjectDispatch st) world :=
    ⟨get_object_dispatch_eval_memory rep.evaluation frame,get_object_symbol_scan rep.symbols frame,
      by simpa only [readByteReg,frame.registers] using rep.pending,rep.environment⟩
  have actualDestination : ((getObjectDispatch st).regs .di).toNat=32768+4*reader.eval.data.next+token.length := by
    simpa only [frame.registers] using destination
  have actualZero : readByteReg (getObjectDispatch st) .bh=0 := by
    simpa only [readByteReg,frame.registers] using zero
  obtain ⟨count,out,run,steps,bios,post,preserved⟩ := intern_reader_spare_resource_execution actualResources allowance
    (get_object_dispatch_spare_bytes spare frame) (by simpa only [frame.registers] using separate) within sourceRoom
    codeSeparate fieldsFrontier actualRep (get_object_token_rep tokenRep frame) nonempty actualDestination
    dispatch.2.2.1 internEntry (by simpa only [frame.segments] using es) (frame.direction.trans forward) actualZero
    (by simpa only [frame.segments] using cs) (by simpa only [frame.segments] using ss)
  have whole : BiosExecution (2+count) st out world world [] := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 bios
  exact ⟨2+count,out,bios_execution_steps whole,whole,AssemblyReader.ReadObject.atom notOpening nonempty,
    get_object_dispatch_reader_post frame post,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_dispatch_spare_bytes
#print axioms SectorLisp.X86.get_object_dispatch_reader_post
#print axioms SectorLisp.X86.get_object_atom_spare_resource_execution
