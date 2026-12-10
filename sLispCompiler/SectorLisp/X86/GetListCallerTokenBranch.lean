import SectorLisp.X86.GetListCallerTokenReturn
import SectorLisp.X86.GetListDispatch
import SectorLisp.X86.GetListTokenDispatchBridge

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- ONE complete actual GetList288 first-caller-return trace yields its first
scanner segment, actual return suffix, actual CMP/JE, computed token and
full semantic branch post. The SAME remaining caller trace starts at371
exactly for token[41], otherwise295. Both branches are retained; no supplied
segmentation, token result, branch IP or successful NIL/recursive-list post is
required. Actual worlds/events/counts preserve the original trace partition. -/
theorem get_list_caller_token_branch {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned middle : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+5+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧ ArchitectureCore.Steps 2 returned middle ∧
      BiosExecutionPrefix (internCallerBoundary before) (scanCount+5) before middle world next scanEvents ∧
      BiosExecutionUntil (internCallerBoundary before) remaining middle out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      GetListTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result ∧
      returned.ip=291 ∧ returned.regs .sp=before.regs .sp ∧ middle.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=41 ↔ result.token=[41]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,dispatchCount,stopped,returned,next,scanEvents,tailEvents,result,
      tokenCost,eventOrder,scanRun,suffixSteps,tokenPrefix,callerTail,observed,post,
      returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_list_caller_token_return assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  have returnedActive := intern_caller_same_stack_active returnedStack
  have compareActive := intern_caller_same_stack_active
    (show (getListCompare returned).regs .sp=before.regs .sp from returnedStack)
  obtain ⟨remaining,dispatchCost,dispatchPrefix,tail,dispatchSteps,dispatchCode,dispatchPost⟩ :=
    get_list_until_dispatch post.code returnedEntry returnedActive compareActive callerTail
  have middleStack : (getListDispatch returned).regs .sp=before.regs .sp :=
    (congrFun dispatchPost.registers .sp).trans returnedStack
  have branch := get_list_token_dispatch_post post classification dispatchPost dispatchCode
  have fullPrefix : BiosExecutionPrefix (internCallerBoundary before) (scanCount+5) before
      (getListDispatch returned) world next scanEvents := by
    simpa only [Nat.add_assoc,List.append_nil] using bios_prefix_append tokenPrefix dispatchPrefix
  exact ⟨scanCount,remaining,stopped,returned,getListDispatch returned,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,dispatchSteps,fullPrefix,tail,observed,post,branch,
    returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_caller_token_branch
