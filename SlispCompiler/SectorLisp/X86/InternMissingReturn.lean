import SectorLisp.X86.InternMissingSearch
import SectorLisp.X86.InternCopyRepresentation
import SectorLisp.X86.InternCopyTable

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure InternNewNamePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch finish : Nat) (token : List Byte) (records : List (Nat × List Byte)) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  result : out.regs .ax = encodePtr (.atom finish)
  resultBound : finish < 32768
  restored : out.regs .cx = before.regs .cx
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  stack : out.regs .sp = before.regs .sp+4
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 (records++[(finish,token)]) (finish+token.length+1)
  firstMatch : firstInitialName token (records++[(finish,token)]) = some finish
  registers : ∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- The actual empty-candidate state has only count CX. Compose its real
REP/POP/RET with the earlier heap frontier and saved stack word, append the
RAM name record, and return the original caller. Every admitted copy-return
trace has this full typed post; no selected output or memory oracle is assumed.
The next empty byte is an explicit original resource fact because REP does
not write it. Initial189 reachability is a separate prefix composition. -/
theorem intern_missing_copy_return_execution {semantic : AssemblyLisp.EvalState} {before current : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (missing : firstInitialName token records = none)
    (nonempty : token ≠ []) (scratchWord : before.regs .cx = BitVec.ofNat 16 scratch)
    (copyEntry : InternMissingCopyEntryPost before current scratch finish token)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs = 0x7c0)
    (ss : before.segments .ss = 0x7c0) (es : before.segments .es = 0x7c0)
    (forward : before.flags.direction = false)
    (sourceEnd : scratch+token.length+1 < 65536) (destinationEnd : finish+token.length+1 < 32768)
    (codeSeparate : 471 ≤ finish) (tokenSeparate : finish+token.length+1 ≤ scratch)
    (stackSeparate : finish+token.length+1 ≤ (before.regs .sp).toNat)
    (stackBound : (before.regs .sp).toNat+3 < 32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < finish)
    (empty : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0)
    (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 3 current out ∧ BiosExecution 3 current out world world [] ∧
      InternNewNamePost semantic before out scratch finish token records ∧
      (∀ actual, ArchitectureCore.Steps 3 current actual → BiosExecution 3 current actual world world [] ∧
        InternNewNamePost semantic before actual scratch finish token records) := by
  have frame := copyEntry.frame
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  have cache := frame.registers .bp (by decide) (by decide) (by decide) (by decide)
  have ds : current.segments .ds = 0x7c0 := (congrFun frame.segments .ds).trans rep.heap.ds
  have actualEs : current.segments .es = 0x7c0 := (congrFun frame.segments .es).trans es
  have actualCs : current.segments .cs = 0x7c0 := (congrFun frame.segments .cs).trans cs
  have actualSs : current.segments .ss = 0x7c0 := (congrFun frame.segments .ss).trans ss
  have actualForward : current.flags.direction = false := frame.direction.trans forward
  have actualToken := intern_search_token tokenRep frame
  have actualScan : SymbolScanRep current 0 records finish := by
    refine ⟨scanRep.chain,?_,?_,scanRep.bounded⟩
    · intro symbol name member
      have old := scanRep.names symbol name member
      exact ⟨intern_search_name old.1 frame,old.2⟩
    · simpa only [frame.memory,frame.segments] using scanRep.terminal
  have actualEmpty : current.memory (physical (current.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0 := by
    simpa only [frame.memory,frame.segments] using empty
  have returnedCopy := intern_copy_return_execution copyEntry.source copyEntry.destination copyEntry.counter
    actualForward ds actualEs actualSs actualCs sourceEnd destinationEnd codeSeparate
    (by rw [stack]; exact stackSeparate) (by rw [stack]; exact stackBound)
    (intern_search_code code frame) copyEntry.entry world
  have copiedScan := intern_copy_symbol_scan actualScan actualToken nonempty copyEntry.source copyEntry.destination
    copyEntry.counter actualForward ds actualEs (by omega) sourceEnd destinationEnd actualEmpty
  have copiedToken := intern_copy_token_frame actualToken copyEntry.source copyEntry.destination copyEntry.counter
    actualForward ds actualEs sourceEnd destinationEnd tokenSeparate
  have compose : ∀ out : State, RuntimeCodeLoaded out → InternCopyReturnPost current out →
      InternNewNamePost semantic before out scratch finish token records := by
    intro out outCode post
    have outSegments : out.segments = before.segments := post.segments.trans frame.segments
    have returnedWord : loadWord current .ss (current.regs .sp+2) = loadWord before .ss (before.regs .sp+2) := by
      simp only [loadWord,frame.memory,frame.segments,stack]
    have outRep := intern_copy_return_eval_memory rep frame.memory frame.segments cache
      (copyEntry.saved.trans scratchWord.symm) copyEntry.source copyEntry.destination copyEntry.counter
      actualForward actualEs sourceEnd destinationEnd fields post
    refine ⟨outRep,outCode,post.result.trans copyEntry.candidate,by omega,
      post.restored.trans (copyEntry.saved.trans scratchWord.symm),post.returned.trans returnedWord,
      by rw [post.stack,stack],?_,?_,first_initial_name_append_new missing,?_,outSegments,
      (congrArg (fun flags => flags.direction) post.flags).trans frame.direction,
      (congrArg (fun flags => flags.interrupt) post.flags).trans frame.interrupt,
      (congrArg (fun flags => flags.trap) post.flags).trans frame.trap,?_⟩
    · have copySegments := (intern_copy_data_frame current).2.1
      refine ⟨copiedToken.bound,copiedToken.nonzero,?_,?_⟩
      · intro i inside
        simpa only [post.memory,post.segments,copySegments] using copiedToken.bytes i inside
      · simpa only [post.memory,post.segments,copySegments] using copiedToken.terminator
    · have copySegments := (intern_copy_data_frame current).2.1
      refine ⟨copiedScan.chain,?_,?_,copiedScan.bounded⟩
      · intro symbol name member
        have old := copiedScan.names symbol name member
        refine ⟨symbolName_frame old.1 ?_,old.2⟩
        intro i inside
        rw [post.memory,post.segments,copySegments]
      · simpa only [post.memory,post.segments,copySegments] using copiedScan.terminal
    · intro reg notAx notCx notSp notSi notDi
      exact (post.registers reg notCx notSp notSi notDi).trans (frame.registers reg notDi notAx notSi notCx)
    · intro offset above bounded
      have actualAbove : (current.regs .sp).toNat ≤ offset.toNat := by rw [stack]; exact above
      have oldWord : loadWord current .ss offset = loadWord before .ss offset := by
        simp only [loadWord,frame.memory,frame.segments]
      exact (post.callerWords offset actualAbove bounded).trans oldWord
  exact ⟨internCopyReturn current,returnedCopy.1,returnedCopy.2.1,
    compose _ returnedCopy.2.2.1 returnedCopy.2.2.2.1,
    fun actual observed => by
      obtain ⟨bios,actualCode,actualPost⟩ := returnedCopy.2.2.2.2 actual observed
      exact ⟨bios,compose actual actualCode actualPost⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_missing_copy_return_execution
