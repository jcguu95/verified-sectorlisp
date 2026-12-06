import SectorLisp.X86.GetTokenEchoSingle
import SectorLisp.X86.GetTokenEchoCr

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Actual PutChar normalizes a CR lookahead to LF; the BP keyboard cache
retains the original scan/ASCII word independently of this echoed byte. -/
def normalizeEchoByte (byte : Byte) : Byte := if byte=BitVec.ofNat 8 13 then BitVec.ofNat 8 10 else byte

structure GetTokenEchoPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=105
  representation : EvalMemoryRep (getTokenEchoState semantic before) out
  prefixRep : TokenPrefixRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  cache : out.regs .bp=before.regs .ax
  stack : out.regs .sp=before.regs .sp
  oldCharacter : readByteReg out .al=readByteReg before .dl
  newCharacter : readByteReg out .dl=normalizeEchoByte (readByteReg before .al)
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- Both complete serviced echo paths expose the same CPU/representation
contract. No CR exclusion is imposed on the combined contract. -/
theorem get_token_echo_single_post {semantic : AssemblyLisp.EvalState} {before out : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
    (post : GetTokenEchoSinglePost semantic before out scratch token records finish) :
    GetTokenEchoPost semantic before out scratch token records finish := by
  exact ⟨post.entry,post.representation,post.prefixRep,post.scanRep,post.code,post.cache,post.stack,
    post.oldCharacter,by simpa only [normalizeEchoByte,if_neg notCr] using post.newCharacter,
    post.segments,post.registers,post.direction,post.interrupt,post.trap,post.callerWords⟩

theorem get_token_echo_cr_post {semantic : AssemblyLisp.EvalState} {before out : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (post : GetTokenEchoCrPost semantic before out scratch token records finish) :
    GetTokenEchoPost semantic before out scratch token records finish := by
  exact ⟨post.entry,post.representation,post.prefixRep,post.scanRep,post.code,post.cache,post.stack,
    post.oldCharacter,by simpa only [normalizeEchoByte,if_pos cr] using post.newCharacter,
    post.segments,post.registers,post.direction,post.interrupt,post.trap,post.callerWords⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_single_post
#print axioms SectorLisp.X86.get_token_echo_cr_post
