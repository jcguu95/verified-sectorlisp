import SlispCompiler.Correctness.FullImageGetTokenSourceInitializationBios
import SlispCompiler.Correctness.FullImageGetTokenScannerSaved
import SlispCompiler.Correctness.FullImageGetTokenRepeatDomain
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Original READ independently establishes the actual scanner domain.
Aided by Muse Spark and Codex. -/
/-- Real raw182 CALL/patch/initialization/scanner construct the initial
label21 domain in10/15 BIOS steps. Bounds are original SP/buffer/scratch and
future finite input allowance, not callee success or reconstructed memory. -/
theorem fullCompile_getToken_source_saved_domain {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve allowance : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 14≤reserve)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+allowance+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+allowance+1 ≤ (loadWord machine .ds 0xfffe).toNat) :
    ∃ target out count, SectorLisp.X86.BiosExecution count machine out world world [] ∧
      count = (if (readByteReg machine .dl).toNat≤32 then 10 else 15) ∧
      FullImageTokenKeyboardDomain image semantic out limit (reserve-2) target (32768+4*semantic.eval.data.next)
        world cursor (appendTokenByte (readByteReg machine .dl) []) allowance ∧
      readByteReg out .dl = readByteReg machine .dl ∧ out.regs .sp = machine.regs .sp-2 ∧
      loadWord out .ss (out.regs .sp) = 185 ∧
      (32 < (readByteReg machine .dl).toNat → ∃ front, appendTokenByte (readByteReg machine .dl) [] = front++[BitVec.ofNat 8 (out.regs .si).toNat]) := by
  obtain ⟨initialTarget,_,_,initial,initialPre,initialQueue,initialIp,di,empty,found,initialSp,initialWord,initialBuffer,initialDl⟩ :=
    fullCompile_getToken_source_initialization_bios compiled pre keyboard stackSafe
  let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine initialTarget)
  let scratch := 32768+4*semantic.eval.data.next
  have capacity := initialPre.representation.runtime.evaluation.heap.capacity
  have initialDi : (entered.regs .di).toNat = scratch := by rw [di,encodeCell_toNat capacity]
  have destination : entered.regs .di = BitVec.ofNat 16 (scratch+([] : List Byte).length) := by simpa [scratch,encodeCell] using di
  have initialSafe : (entered.regs .di).toNat ≤ (loadWord entered .ds 0xfffe).toNat := by
    rw [initialDi,initialBuffer];have h := bufferRoom;change scratch+allowance+1≤_ at h;omega
  obtain ⟨target,out,count,found,scan,scanCount,outPre,outQueue,outIp,outToken,outDi,outSp,outDl,outBuffer,caller,outSaved⟩ :=
    fullCompile_getToken_scanner_saved compiled initialPre initialQueue found initialIp empty destination
      (by change scratch+0+1<65534;have h := scratchRoom;change scratch+allowance+2<65534 at h;omega)
      (by rw [initialDi];exact Nat.le_refl _) initialSafe
  rw [initialDl] at outToken outDi
  let token := appendTokenByte (readByteReg machine .dl) []
  have tokenLength : token.length ≤ 1 := by unfold token appendTokenByte;split <;> simp
  have outDestination : out.regs .di = BitVec.ofNat 16 (scratch+token.length) := by
    rw [outDi,di]
    by_cases space : (readByteReg machine .dl).toNat≤32
    · simp [token,appendTokenByte,space,scratch,encodeCell]
    · simpa [token,appendTokenByte,space,scratch,encodeCell] using BitVec.ofNat_add_ofNat scratch 1
  have outNat : (out.regs .di).toNat = scratch+token.length := by
    rw [outDestination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := scratchRoom;change scratch+allowance+2<65534 at h;omega)]
  have original := pre.toFullImageCallPre.toExecutionPre
  have lower : 2≤(machine.regs .sp).toNat := by have h := original.room.lower;omega
  have calledNat : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have upper : (entered.regs .sp).toNat+3<32768 := by
    rw [initialSp,calledNat];have h := original.room.upper;omega
  have buffer := outBuffer.trans initialBuffer
  have sp := outSp.trans initialSp
  have full : FullImageTokenKeyboardDomain image semantic out limit (reserve-2) target scratch world cursor token allowance := by
    refine ⟨outPre,by omega,outQueue,found,outIp,?_,by dsimp [scratch];omega,outDestination,?_,?_,?_,?_⟩
    · simpa [token,appendTokenByte] using outToken
    · rw [outNat];dsimp [scratch];omega
    · have h := scratchRoom;change scratch+allowance+2<65534 at h;omega
    · rw [outNat,buffer];have h := bufferRoom;change scratch+allowance+1≤_ at h;omega
    · rw [outSp];exact upper
  have countEq : 6+count = if (readByteReg machine .dl).toNat≤32 then 10 else 15 := by
    rw [scanCount,initialDl]
    split <;> rfl
  have saved : loadWord out .ss (out.regs .sp) = 185 := by
    rw [outSp]
    exact (caller (entered.regs .sp) (by omega)).trans initialWord
  refine ⟨target,out,6+count,by simpa using bios_execution_append initial scan,countEq,full,outDl.trans initialDl,sp,saved,?_⟩
  intro nonspace
  rw [initialDl] at outSaved
  rw [outSaved nonspace,appendTokenByte,if_neg (by omega : ¬ (readByteReg machine .dl).toNat≤32)]
  exact ⟨[],rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_saved_domain
