import SlispCompiler.Correctness.FullImageGetTokenNativeInitialization
import SlispCompiler.Correctness.FullImageGetTokenScannerBoundary
import SlispCompiler.Correctness.FullImageGetTokenRepeatDomain
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- A true native9 entry independently establishes the actual scanner domain.
Aided by Muse Spark and Codex. -/
/-- Real native9 guard/MOV/scanner construct the initial
label21 domain in8/13 BIOS steps. Bounds are current SP/buffer/scratch and
future finite input allowance, not callee success or reconstructed memory. -/
theorem fullCompile_getToken_native_boundary_domain {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve allowance nativeTarget : Nat} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 12≤reserve)
    (found9 : lookupLabel image.labels 9=.ok nativeTarget) (entry9 : machine.ip=BitVec.ofNat 16 nativeTarget)
    (returnRoom : (machine.regs .sp).toNat+3<32768)
    (future : 1≤allowance)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+allowance+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+allowance+1 ≤ (loadWord machine .ds 0xfffe).toNat) :
    ∃ target out count, SectorLisp.X86.BiosExecution count machine out world world [] ∧
      count = (if (readByteReg machine .dl).toNat≤32 then 8 else 13) ∧
      FullImageTokenKeyboardDomain image semantic out limit reserve target (32768+4*semantic.eval.data.next)
        world cursor (appendTokenByte (readByteReg machine .dl) []) allowance ∧
      readByteReg out .dl = readByteReg machine .dl ∧ out.regs .sp = machine.regs .sp ∧
      loadWord out .ss (out.regs .sp) = loadWord machine .ss (machine.regs .sp) ∧
      (32 < (readByteReg machine .dl).toNat → ∃ front, appendTokenByte (readByteReg machine .dl) [] = front++[BitVec.ofNat 8 (out.regs .si).toNat]) ∧ loadWord out .ds 0xfffc=loadWord machine .ds 0xfffc := by
  obtain ⟨initial,initialPre,initialQueue,initialIp,di,empty,found,initialMemory,initialSegments,initialRegs,initialWords⟩ :=
    fullCompile_getToken_native_initialization compiled pre keyboard found9 entry9 stackSafe
  let entered := fullImageGetTokenNativeInitialized machine
  have initialSp : entered.regs .sp=machine.regs .sp := initialRegs .sp (by decide)
  have initialWord : loadWord entered .ss (entered.regs .sp)=loadWord machine .ss (machine.regs .sp) := by
    rw [initialSp];exact initialWords _
  have initialBuffer : loadWord entered .ds 0xfffe=loadWord machine .ds 0xfffe := by
    change read16 entered.memory (physical (entered.segments .ds) 0xfffe)=_
    rw [initialMemory,initialSegments];rfl
  have initialBoundary : loadWord entered .ds 0xfffc=loadWord machine .ds 0xfffc := by
    change read16 entered.memory (physical (entered.segments .ds) 0xfffc)=_
    rw [initialMemory,initialSegments];rfl
  have initialDx : entered.regs .dx=machine.regs .dx := initialRegs .dx (by decide)
  have initialDl : readByteReg entered .dl=readByteReg machine .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,initialDx]
  let scratch := 32768+4*semantic.eval.data.next
  have capacity := initialPre.representation.runtime.evaluation.heap.capacity
  have initialDi : (entered.regs .di).toNat = scratch := by rw [di,encodeCell_toNat capacity]
  have destination : entered.regs .di = BitVec.ofNat 16 (scratch+([] : List Byte).length) := by simpa [scratch,encodeCell] using di
  have initialSafe : (entered.regs .di).toNat ≤ (loadWord entered .ds 0xfffe).toNat := by
    rw [initialDi,initialBuffer];have h := bufferRoom;change scratch+allowance+1≤_ at h;omega
  obtain ⟨target,out,count,found,scan,scanCount,outPre,outQueue,outIp,outToken,outDi,outSp,outDl,outBuffer,caller,outSaved,outBoundary⟩ :=
    fullCompile_getToken_scanner_boundary compiled initialPre initialQueue found initialIp empty destination
      (by change scratch+0+1<65532;have h := scratchRoom;change scratch+allowance+2<65534 at h;omega)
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
  have upper : (entered.regs .sp).toNat+3<32768 := by rw [initialSp];exact returnRoom
  have buffer := outBuffer.trans initialBuffer
  have sp := outSp.trans initialSp
  have full : FullImageTokenKeyboardDomain image semantic out limit reserve target scratch world cursor token allowance := by
    refine ⟨outPre,by omega,outQueue,found,outIp,?_,by dsimp [scratch];omega,outDestination,?_,?_,?_,?_⟩
    · simpa [token,appendTokenByte] using outToken
    · rw [outNat];dsimp [scratch];omega
    · have h := scratchRoom;change scratch+allowance+2<65534 at h;omega
    · rw [outNat,buffer];have h := bufferRoom;change scratch+allowance+1≤_ at h;omega
    · rw [outSp];exact upper
  have countEq : 4+count = if (readByteReg machine .dl).toNat≤32 then 8 else 13 := by
    rw [scanCount,initialDl]
    split <;> rfl
  have saved : loadWord out .ss (out.regs .sp) = loadWord machine .ss (machine.regs .sp) := by
    rw [outSp]
    exact (caller (entered.regs .sp) (by omega)).trans initialWord
  refine ⟨target,out,4+count,by simpa using bios_execution_append initial scan,countEq,full,outDl.trans initialDl,sp,saved,?_,outBoundary.trans initialBoundary⟩
  intro nonspace
  rw [initialDl] at outSaved
  rw [outSaved nonspace,appendTokenByte,ite_eq_right (by omega : ¬ (readByteReg machine .dl).toNat≤32)]
  exact ⟨[],rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_boundary_domain
