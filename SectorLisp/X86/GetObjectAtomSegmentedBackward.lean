import SectorLisp.X86.GetObjectTokenBranchBackward
import SectorLisp.X86.GetObjectTokenAtomCallerReturn
import SectorLisp.X86.GetObjectAtomForward

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Inverse correspondence for an actual segmented atomic READ execution
rooted at original182: scanner first118, decoded return/dispatch and an
arbitrary finite first-caller-return Intern tail. The computed token and atom,
full Lisp memory representation and original caller frame are outputs.
Initial append resources are quantified over computed scanner results;
there is no supplied token, Lisp result, firmware supply or final-state oracle.
Extraction of these operational segments from one whole READ Until remains
separate from this composition theorem. -/
theorem get_object_atom_segmented_backward {semantic : AssemblyLisp.EvalState}
    {before stopped returned middle out : State} {world after final : BiosWorld}
    {finish count internCount : Nat} {records : List (Nat × List Byte)}
    {events internEvents : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped returned)
    (branchRun : ArchitectureCore.Steps 2 returned middle) (internEntry : middle.ip=189)
    (internRun : BiosExecutionUntil (internCallerBoundary before) internCount middle out after final internEvents) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧ result.token≠[40] ∧
      ArchitectureCore.Steps ((count+5)+internCount) before out ∧
      BiosExecution ((count+5)+internCount) before out world final events ∧
      GetObjectAtomPost semantic before out final records finish result ∧ internEvents=[] := by
  obtain ⟨result,branchSteps,branchBios,observed,notOpening,branch,tokenPost,returnedStack⟩ :=
    get_object_token_branch_backward assumptions rep scan code entry room forward cs es ss lower upper fields
      tableSeparate zero run suffixRun branchRun internEntry
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper
    fields tableSeparate zero world
  obtain ⟨scanRemaining,scanCount,scanTail⟩ := get_object_token_until_call code entry (bios_until_stopped run) run
  have callRegs := get_object_token_call_registers before
  have returnedSegments : returned.segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have returnedForward : returned.flags.direction=false := tokenPost.direction.trans prepared.forward
  have returnedZero : readByteReg returned .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prepared.zero
  have returnedUpper : (returned.regs .sp).toNat+1<32768 := by rw [returnedStack]; exact upper
  have actualAppend : firstInitialName result.token records=none →
      InternAppendResources (keyboardEchoState semantic result.cache) returned
        (32768+4*semantic.data.next) finish result.token := by
    intro missing
    have calledResources := get_object_token_call_append_resources (appendResources result observed missing)
      entry rep.heap.ds ss lower upper
    exact get_token_procedure_append_resources assumptions prepared.representation prepared.symbols prepared.code
      prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixRun tokenPost calledResources
  have boundary : internCallerBoundary returned = internCallerBoundary before := by
    funext current
    unfold internCallerBoundary
    rw [returnedStack]
  have callerRun : BiosExecutionUntil (internCallerBoundary returned) internCount middle out after final internEvents := by
    rw [boundary]
    exact internRun
  obtain ⟨internPost,worldSame,eventSame⟩ := get_object_token_atom_caller_return branch observed notOpening
    ((congrFun returnedSegments .es).trans es) returnedForward returnedZero
    ((congrFun returnedSegments .cs).trans cs) ((congrFun returnedSegments .ss).trans ss)
    (by rw [returnedStack]; omega) returnedUpper
    (by intro symbol car cdr defined; rw [returnedStack]; have below := fields symbol car cdr defined; omega)
    (by rw [returnedStack]; omega) actualAppend callerRun
  subst final
  subst internEvents
  have semanticResult := get_object_token_atom_semantic_result branch returnedUpper internPost
  have fullRun : BiosExecution ((count+5)+internCount) before out world after events := by
    simpa only [List.append_nil] using bios_execution_append branchBios (bios_until_raw internRun)
  have originalCaller : loadWord returned .ss (before.regs .sp)=
      loadWord before .ss (before.regs .sp) :=
    get_object_token_return_caller_word tokenPost entry ss lower upper (Nat.le_refl _) upper
  have returnedIp : out.ip=loadWord before .ss (before.regs .sp) := by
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
    have aboveReturned : (returned.regs .sp).toNat≤offset.toNat := by rw [returnedStack]; exact above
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
      semanticResult.2.2,internPost.firstMatch,returnedIp,stack,pending,tokenPost.remaining,
      internPost.segments.trans returnedSegments,
      internPost.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      internPost.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      internPost.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),caller,registers⟩
  exact ⟨result,observed,notOpening,bios_execution_steps fullRun,fullRun,post,rfl⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_atom_segmented_backward
