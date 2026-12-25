import SlispCompiler.Correctness.FullImageGetTokenLookRuntime
import SlispCompiler.Correctness.FullImageNativeBranchTrampoline
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real current-memory scanner lookahead/branch BIOS execution.
Aided by Muse Spark and Codex. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)

/-- The four actual MOV/CMP/JBE/E9 instructions construct a BIOS CPU trace
at the same full-resource/token/queue endpoint, preserving live RAM/SP/SI. -/
theorem fullCompile_getToken_look_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) :
    ∃ next out, lookupLabel image.labels 21 = .ok next ∧ RuntimeCore.Steps 4 before out ∧
      SectorLisp.X86.BiosExecution 4 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+12)) ∧
      readByteReg out .al = readByteReg before .dl ∧ TokenPrefixRep out scratch token ∧
      out.regs .di = before.regs .di ∧ out.regs .sp = before.regs .sp ∧ out.regs .si = before.regs .si ∧
      out.memory = before.memory ∧ out.segments = before.segments := by
  obtain ⟨actual,next,actualFound,nextFound,base,_,whole⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨look,lookPre,lookQueue,lookIp,character,below,lookMemory,di⟩ :=
    fullCompile_getToken_look_compare_runtime compiled pre keyboard found entry
  let compared := getTokenLoopSpace before
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 8) whole
  have relative : target+4-image.layout.codeStart = target-image.layout.codeStart+4 := by omega
  have bound : target+4+8 ≤ 65536 := by have h := fullCompile_getToken_look_bound compiled found;omega
  obtain ⟨out,branch,_,outPre,outQueue,ip,memory,segments,regs,_⟩ :=
    fullImage_native_branch_trampoline (site := target+4) (next := next) (opcode := 0x76) (condition := .belowOrEqual)
      compiled lookPre lookQueue (by omega) bound
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,List.map_append,relativeBytes,wordBytes,Nat.add_assoc] using branchWindow)
      lookIp (by decide) (by intro tail;rfl)
  have run : RuntimeCore.Steps 4 before out := runtime_append look branch
  have finalMemory := memory.trans lookMemory
  have finalSegments : out.segments = before.segments := segments
  have token : TokenPrefixRep out scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [finalMemory,finalSegments]
    exact tokenRep.bytes i inside
  have preserved : ∀ reg, reg ≠ .ax → compared.regs reg = before.regs reg := by
    intro reg apart
    exact writeByteReg_other_word before .al _ reg apart
  refine ⟨next,out,nextFound,run,bios_execution_base_steps run world,outPre,outQueue,?_,?_,token,
    (congrFun regs .di).trans di,(congrFun regs .sp).trans (preserved .sp (by decide)),
    (congrFun regs .si).trans (preserved .si (by decide)),finalMemory,finalSegments⟩
  · rw [below] at ip
    simpa [Nat.add_assoc] using ip
  · simpa only [readByteReg,regs] using character
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_bios
