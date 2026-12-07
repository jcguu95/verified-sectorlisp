import SectorLisp.X86.GetListTokenFirstStop
import SectorLisp.X86.GetListTokenCallerFrames
import SectorLisp.X86.GetListTokenDispatchBridge
import SectorLisp.X86.GetListNilReturn

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Empty GetList returns NIL with the real final keyboard cache and pending
lookahead. All original heap/atomic/caller state and the ordered symbol table
are retained. No cons is allocated by the closing-token path. -/
structure GetListEmptyPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (after : BiosWorld) (records : List (Nat × List Byte)) (finish : Nat) (result : TokenScanResult) : Prop where
  representation : EvalMemoryRep (keyboardEchoState semantic result.cache) out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax=encodePtr (.atom 0)
  cache : out.regs .bp=result.cache.word
  pending : readByteReg out .dl=result.pending
  remaining : after.keys=result.remaining
  token : ScratchTokenRep out (32768+4*semantic.data.next) result.token
  symbols : SymbolScanRep out 0 records finish
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg

/-- Compose actual token, closing dispatch and NIL-return posts back to the
original288 caller. This is a frame composition lemma; the execution theorem
below proves that these posts belong to the same constructed machine trace. -/
theorem get_list_empty_post {semantic : AssemblyLisp.EvalState}
    {before stopped returned middle out : State} {after : BiosWorld} {finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (tokenPost : GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned after
      (32768+4*semantic.data.next) records finish result)
    (branch : GetListTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result)
    (nilPost : GetListNilReturnPost (keyboardEchoState semantic result.cache) middle out)
    (entry : before.ip=288) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (returnedStack : returned.regs .sp=before.regs .sp) :
    GetListEmptyPost semantic before out after records finish result := by
  have frame := nilPost.frame
  have callRegs := get_list_token_call_registers before
  have returnedSegments : returned.segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have middleStack : middle.regs .sp=before.regs .sp :=
    (congrFun branch.frame.registers .sp).trans returnedStack
  have returnedIp : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [frame.returned,middleStack]
    have middleWord : loadWord middle .ss (before.regs .sp)=loadWord returned .ss (before.regs .sp) := by
      simp only [loadWord,branch.frame.memory,branch.frame.segments]
    exact middleWord.trans (get_list_token_return_caller_word tokenPost entry ss lower upper (Nat.le_refl _) upper)
  have pending : readByteReg out .dl=result.pending := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [frame.registers .dx (by decide) (by decide)]
    exact branch.pending
  have token : ScratchTokenRep out (32768+4*semantic.data.next) result.token := by
    refine ⟨branch.token.bound,branch.token.nonzero,?_,?_⟩
    · intro i inside
      simpa only [frame.memory,frame.segments] using branch.token.bytes i inside
    · simpa only [frame.memory,frame.segments] using branch.token.terminator
  have symbols : SymbolScanRep out 0 records finish := by
    refine ⟨branch.symbols.chain,?_,?_,branch.symbols.bounded⟩
    · intro symbol name member
      have old := branch.symbols.names symbol name member
      refine ⟨symbolName_frame old.1 ?_,old.2⟩
      intro i inside
      rw [frame.memory,frame.segments]
    · simpa only [frame.memory,frame.segments] using branch.symbols.terminal
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    have unchanged : loadWord out .ss offset=loadWord returned .ss offset := by
      simp only [loadWord,frame.memory,frame.segments,branch.frame.memory,branch.frame.segments]
    exact unchanged.trans (get_list_token_return_caller_word tokenPost entry ss lower upper above bounded)
  have registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp notBp notSi notDi
    exact (frame.registers reg notAx notSp).trans ((congrFun branch.frame.registers reg).trans
      ((tokenPost.registers reg notAx notDx notSp notBp notSi notDi).trans (callRegs.2.1 reg notSp)))
  exact ⟨nilPost.representation,nilPost.code,nilPost.result,
    (frame.registers .bp (by decide) (by decide)).trans branch.cache,pending,tokenPost.remaining,token,symbols,
    returnedIp,by rw [frame.stack,middleStack],frame.segments.trans (branch.frame.segments.trans returnedSegments),
    frame.direction.trans (branch.frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2))),
    frame.interrupt.trans (branch.frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2))),
    frame.trap.trans (branch.frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2))),caller,registers⟩

/-- A computed closing token and initial GetList resources construct the
actual complete288 CALL/GetToken/CMP/JE/XOR/RET empty-list execution.
The final NIL, cache/lookahead, symbol table and original caller post all
come from this same machine run. Finite BIOS supply and independent ABI
remain explicit; no intermediate successful machine post is assumed. -/
theorem get_list_empty_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result) (closing : result.token=[41])
    (auxiliary : Bool) :
    ∃ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      GetListEmptyPost semantic before out after records finish result := by
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  obtain ⟨count,stopped,after,events,scanRun,suffixRun,tokenSteps,tokenBios,tokenPost,returnedIp,returnedStack,nonempty,lastKey⟩ :=
    get_list_token_first_stop_forward prepared supply room observed
  have calledObserved : scanToken (readByteReg (getListTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact observed
  have dispatch := get_list_token_dispatch_execution assumptions prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanRun calledObserved tokenPost prepared.caller
  have branch := dispatch.2.2.1
  have nilEntry : (getListDispatch (getTokenReturn stopped)).ip=371 := by
    simpa only [if_pos closing] using branch.entry
  have nil := get_list_nil_return_execution branch.representation branch.code nilEntry after auxiliary
  have fullRun : BiosExecution ((1+count+3)+(2+2)) before
      (getListNilReturn auxiliary (getListDispatch (getTokenReturn stopped))) world after events := by
    simpa only [List.append_nil,List.nil_append] using
      bios_execution_append tokenBios (bios_execution_append dispatch.2.1 nil.2.1)
  have post := get_list_empty_post tokenPost branch nil.2.2 entry ss lower upper returnedStack
  exact ⟨_,_,after,events,bios_execution_steps fullRun,fullRun,post⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_empty_post
#print axioms SectorLisp.X86.get_list_empty_forward
