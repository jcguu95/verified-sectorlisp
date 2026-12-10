import SectorLisp.X86.GetTokenProcedureCharacter
import SectorLisp.X86.GetObjectFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Semantic branch target plus the full read-only CPU frame and every
represented object needed by either subsequent READ continuation. -/
structure GetObjectTokenBranchPost (semantic : AssemblyLisp.EvalState)
    (returned out : State) (scratch : Nat) (records : List (Nat × List Byte))
    (finish : Nat) (result : TokenScanResult) : Prop where
  frame : GetObjectDispatchPost returned out
  entry : out.ip=if result.token=[40] then 288 else 189
  representation : EvalMemoryRep (keyboardEchoState semantic result.cache) out
  token : ScratchTokenRep out scratch result.token
  symbols : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  cache : out.regs .bp=result.cache.word
  pending : readByteReg out .dl=result.pending
  destination : out.regs .di=BitVec.ofNat 16 (scratch+result.token.length)

theorem get_object_token_dispatch_post {semantic : AssemblyLisp.EvalState}
    {before stopped returned out : State} {after : BiosWorld} {scratch finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (post : GetTokenScanReturnPost semantic before stopped returned after scratch records finish result)
    (classification : readByteReg returned .al=40 ↔ result.token=[40])
    (frame : GetObjectDispatchPost returned out) (code : RuntimeCodeLoaded out) :
    GetObjectTokenBranchPost semantic returned out scratch records finish result := by
  have target : out.ip=if readByteReg returned .al=40 then 288 else 189 := frame.entry
  have semanticTarget : out.ip=if result.token=[40] then 288 else 189 := by
    rw [target]
    by_cases singleton : result.token=[40]
    · simp only [if_pos singleton,if_pos (classification.mpr singleton)]
    · have other : ¬readByteReg returned .al=40 := fun actual => singleton (classification.mp actual)
      simp only [if_neg singleton,if_neg other]
  have pending : readByteReg out .dl=result.pending := by
    unfold readByteReg
    rw [frame.registers]
    exact post.pending
  exact ⟨frame,semanticTarget,get_object_dispatch_eval_memory post.representation frame,
    get_object_token_rep post.tokenRep frame,get_object_symbol_scan post.symbols frame,code,
    (congrFun frame.registers .bp).trans post.cache,pending,
    (congrFun frame.registers .di).trans post.destination⟩

/-- Actual GetToken86 first-stop execution and its complete return post
entail the semantic READ branch through185 CMP/187 JE. Classification is
derived from the same observed scan, not supplied as a caller/Bios promise.
Every arbitrary admitted two-step branch receives the same full contract. -/
theorem get_object_token_dispatch_execution {semantic : AssemblyLisp.EvalState}
    {before stopped returned : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (post : GetTokenScanReturnPost semantic before stopped returned after
      (32768+4*semantic.data.next) records finish result)
    (caller : loadWord before .ss (before.regs .sp)=185) :
    ArchitectureCore.Steps 2 returned (getObjectDispatch returned) ∧
      BiosExecution 2 returned (getObjectDispatch returned) after after [] ∧
      GetObjectTokenBranchPost semantic returned (getObjectDispatch returned)
        (32768+4*semantic.data.next) records finish result ∧
      (∀ actual, ArchitectureCore.Steps 2 returned actual →
        BiosExecution 2 returned actual after after [] ∧
        GetObjectTokenBranchPost semantic returned actual (32768+4*semantic.data.next) records finish result) := by
  have classification := (get_token_procedure_character assumptions rep scan code entry room forward
    cs es ss lower upper fields tableSeparate run observed post).2
  have returnedIp : returned.ip=185 := post.returned.trans caller
  have dispatch := get_object_dispatch_execution post.code returnedIp after
  have branch := get_object_token_dispatch_post post classification dispatch.2.2.2.1 dispatch.2.2.1
  refine ⟨dispatch.1,dispatch.2.1,branch,?_⟩
  intro actual actualRun
  have facts := dispatch.2.2.2.2 actual actualRun
  exact ⟨facts.1,get_object_token_dispatch_post post classification facts.2.2 facts.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_dispatch_post
#print axioms SectorLisp.X86.get_object_token_dispatch_execution
