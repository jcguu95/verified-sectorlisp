import SectorLisp.X86.GetObjectTokenFirstStop
import SectorLisp.X86.GetObjectTokenAppendEntry
import SectorLisp.X86.GetObjectTokenCallerFrames
import SectorLisp.X86.GetObjectAtomState

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full atomic READ result rooted at the original182 caller. Heap/cache,
ordered names, token, original caller words and nonvolatile CPU frames all
refer to the same actual return, while the atom is computed by internName. -/
structure GetObjectAtomPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (after : BiosWorld) (records : List (Nat × List Byte)) (finish : Nat)
    (tokenResult : TokenScanResult) : Prop where
  representation : EvalMemoryRep (readAtomPreparedState semantic tokenResult.token) out
  code : RuntimeCodeLoaded out
  result : out.regs .ax=encodePtr (.atom (internName tokenResult.token records finish).symbol)
  resultBound : (internName tokenResult.token records finish).symbol<32768
  token : ScratchTokenRep out (32768+4*semantic.data.next) tokenResult.token
  symbols : SymbolScanRep out 0 (internName tokenResult.token records finish).records
    (internName tokenResult.token records finish).finish
  firstMatch : firstInitialName tokenResult.token (internName tokenResult.token records finish).records=
    some (internName tokenResult.token records finish).symbol
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  pending : readByteReg out .dl=tokenResult.pending
  remaining : after.keys=tokenResult.remaining
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg

/-- Computed atomic scanner success and initial READ resources yield the
complete actual182 CALL/GetToken/CMP/JE/Intern/RET execution. Real finite
firmware supply constructs the path; independent ABI assumptions let the
same first-stop path derive last-character classification and initial-empty
preservation. New-name resources are conditional on absence and stated only
in original RAM. Both existing and appended names use the same semantic result.
General list READ and arbitrary full READ inversion remain separate. -/
theorem get_object_atom_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (notOpening : result.token≠[40])
    (appendResources : firstInitialName result.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish result.token) :
    ∃ steps out after events, ArchitectureCore.Steps steps before out ∧
      BiosExecution steps before out world after events ∧
      GetObjectAtomPost semantic before out after records finish result := by
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper
    fields tableSeparate zero world
  obtain ⟨count,stopped,after,events,scanRun,suffixRun,tokenSteps,tokenBios,tokenPost,returnedIp,returnedStack,nonempty,lastKey⟩ :=
    get_object_token_first_stop_forward prepared supply room observed
  have callObserved : scanToken (readByteReg (getObjectTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact observed
  have dispatch := get_object_token_dispatch_execution assumptions prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanRun callObserved tokenPost prepared.caller
  have branch := dispatch.2.2.1
  have callRegs := get_object_token_call_registers before
  have returnedSegments : (getTokenReturn stopped).segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have returnedForward : (getTokenReturn stopped).flags.direction=false :=
    tokenPost.direction.trans prepared.forward
  have returnedZero : readByteReg (getTokenReturn stopped) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prepared.zero
  have returnedUpper : ((getTokenReturn stopped).regs .sp).toNat+1<32768 := by
    rw [returnedStack]
    exact upper
  have actualAppend : firstInitialName result.token records=none →
      InternAppendResources (keyboardEchoState semantic result.cache) (getTokenReturn stopped)
        (32768+4*semantic.data.next) finish result.token := by
    intro missing
    have calledResources := get_object_token_call_append_resources (appendResources missing) entry rep.heap.ds ss lower upper
    exact get_token_procedure_append_resources assumptions prepared.representation prepared.symbols prepared.code
      prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanRun suffixRun tokenPost calledResources
  obtain ⟨internSteps,out,internRun,internBios,internPost,allIntern⟩ := get_object_token_atom_execution branch observed notOpening
    ((congrFun returnedSegments .es).trans es) returnedForward returnedZero
    ((congrFun returnedSegments .cs).trans cs) ((congrFun returnedSegments .ss).trans ss)
    (by rw [returnedStack]; omega) returnedUpper
    (by intro symbol car cdr defined; rw [returnedStack]; have below := fields symbol car cdr defined; omega)
    (by rw [returnedStack]; omega) actualAppend after
  have semanticResult := get_object_token_atom_semantic_result branch returnedUpper internPost
  have fullRun : BiosExecution ((1+count+3)+(2+internSteps)) before out world after events := by
    simpa only [List.append_nil,List.nil_append] using
      bios_execution_append tokenBios (bios_execution_append dispatch.2.1 internBios)
  have originalCaller : loadWord (getTokenReturn stopped) .ss (before.regs .sp)=
      loadWord before .ss (before.regs .sp) :=
    get_object_token_return_caller_word tokenPost entry ss lower upper (Nat.le_refl _) upper
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [internPost.returned,returnedStack]
    exact originalCaller
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [internPost.stack,returnedStack]
  have pending : readByteReg out .dl=result.pending := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [internPost.registers .dx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact tokenPost.pending
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have aboveReturned : ((getTokenReturn stopped).regs .sp).toNat≤offset.toNat := by rw [returnedStack]; exact above
    exact (internPost.callerWords offset aboveReturned bound).trans
      (get_object_token_return_caller_word tokenPost entry ss lower upper above bound)
  have registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp notBp notSi notDi
    have tokenFrame := (tokenPost.registers reg notAx notDx notSp notBp notSi notDi).trans (callRegs.2.1 reg notSp)
    by_cases cx : reg=.cx
    · subst reg
      exact internPost.restored.trans tokenFrame
    · exact (internPost.registers reg notAx cx notSp notSi notDi notBp).trans tokenFrame
  have post : GetObjectAtomPost semantic before out after records finish result :=
    ⟨semanticResult.1,internPost.code,semanticResult.2.1,internPost.resultBound,internPost.tokenRep,
      semanticResult.2.2,internPost.firstMatch,returned,stack,pending,tokenPost.remaining,
      internPost.segments.trans returnedSegments,
      internPost.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      internPost.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      internPost.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),caller,registers⟩
  exact ⟨_,out,after,events,bios_execution_steps fullRun,fullRun,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_atom_forward
