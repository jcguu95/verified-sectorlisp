import SectorLisp.X86.ReadBuiltinEntryBios
import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.RuntimeCallEntry

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- This source uses the corrected eleven-step ReadBuiltinEntryBios API:
readBuiltinPrepare at180 moves raw BP into DX before Read182. Its owner must
integrate the immutable r320 current-only repair; the older ten-step source
is not evidence for this entry. No existing source is overwritten here. -/
private theorem observed_read_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

private theorem observed_read_branch_frame (before : State) (condition : Condition) (offset : Word) :
    PairlisControlFrame before (execute (.branch condition offset) 2 before) := by
  simp only [execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_read_tail_frame (before : State) : PairlisControlFrame before (carBranch4 before) := by
  have first : PairlisControlFrame before (carBranch1 before) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have second := observed_read_branch_frame (carBranch1 before) .equal (signedByte 151)
  have third : PairlisControlFrame (carBranch2 before) (carBranch3 before) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fourth := observed_read_branch_frame (carBranch3 before) .equal (signedByte 168)
  exact builtin_control_frame_trans (builtin_control_frame_trans (builtin_control_frame_trans first second) third) fourth

private theorem observed_read_tail_ips {st : State} (word : st.regs .ax = 23) (entry : st.ip = 260) :
    (carBranch1 st).ip = 262 ∧ (carBranch2 st).ip = 264 ∧
    (carBranch3 st).ip = 266 ∧ (carBranch4 st).ip = 180 := by
  have zero1 : (carBranch1 st).flags.zero = false := by
    change ((readByteReg st .al-BitVec.ofNat 8 28) == 0) = false
    simp only [readByteReg,byteRegWord,byteRegHigh,word]
    decide
  have registers : (carBranch2 st).regs = st.regs := by
    have compared : PairlisControlFrame st (carBranch1 st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have branched := observed_read_branch_frame (carBranch1 st) .equal (signedByte 151)
    exact branched.registers.trans compared.registers
  have zero3 : (carBranch3 st).flags.zero = true := by
    change ((readByteReg (carBranch2 st) .al-BitVec.ofNat 8 23) == 0) = true
    simp only [readByteReg,byteRegWord,byteRegHigh,registers,word]
    decide
  have ip1 : (carBranch1 st).ip = 262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [entry] <;> simp [byteAluData,setIp] <;> decide
  have ip2 : (carBranch2 st).ip = 264 := by
    unfold carBranch2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,zero1,setIp]
    rw [ip1] <;> simp [byteAluData,setIp] <;> decide
  have ip3 : (carBranch3 st).ip = 266 := by
    unfold carBranch3
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip2] <;> simp [byteAluData,setIp] <;> decide
  have ip4 : (carBranch4 st).ip = 180 := by
    unfold carBranch4
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,zero3,setIp]
    rw [ip3] <;> simp [byteAluData,setIp] <;> decide
  exact ⟨ip1,ip2,ip3,ip4⟩

/-- Four actual CMP/JE heads distinguish PRINT28 and READ23; the READ
branch reaches180, preserving the original observed endpoint/world/events. -/
theorem read_builtin_bounded_until_tail {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=23) (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (carBranch4 before) actual world after events ∧
      RuntimeCodeLoaded (carBranch4 before) ∧ PairlisControlFrame before (carBranch4 before) ∧
      (carBranch4 before).ip=180 := by
  have ips := observed_read_tail_ips word entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .printCompare entry
    (excluded _ bounded) (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (carBranch1 before) actual world after events at tail1
  have code1 : RuntimeCodeLoaded (carBranch1 before) := code
  have sp1 : (carBranch1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head code1 .printBranch ips.1
    (excluded _ (by simpa only [sp1] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt count2 (carBranch2 before) actual world after events at tail2
  have frame2 := observed_read_branch_frame (carBranch1 before) .equal (signedByte 151)
  have code2 : RuntimeCodeLoaded (carBranch2 before) := observed_read_code code1 frame2.memory frame2.segments
  have sp2 : (carBranch2 before).regs .sp=before.regs .sp := (congrFun frame2.registers .sp).trans sp1
  obtain ⟨count3,cost3,tail3⟩ := builtin_fixed_until_cpu_head code2 .readCompare ips.2.1
    (excluded _ (by simpa only [sp2] using bounded)) (by decide) (by decide) (by decide) tail2
  change BiosExecutionUntil halt count3 (carBranch3 before) actual world after events at tail3
  have code3 : RuntimeCodeLoaded (carBranch3 before) := code2
  have sp3 : (carBranch3 before).regs .sp=before.regs .sp := sp2
  obtain ⟨remaining,cost4,tail⟩ := builtin_fixed_until_cpu_head code3 .readBranch ips.2.2.1
    (excluded _ (by simpa only [sp3] using bounded)) (by decide) (by decide) (by decide) tail3
  change BiosExecutionUntil halt remaining (carBranch4 before) actual world after events at tail
  have frame := observed_read_tail_frame before
  exact ⟨remaining,by omega,tail,observed_read_code code frame.memory frame.segments,frame,ips.2.2.2⟩

/-- Pinned MOV DX,BP at180 is a real fetched FullCore head. The actual
reader lookahead is prepared from raw BP, without assuming input DL. -/
theorem read_builtin_prepare_bounded_until {halt : State → Prop} {count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=180) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=1+remaining ∧
      BiosExecutionUntil halt remaining (readBuiltinPrepare before) actual world after events := by
  have instruction : FullCore.step before=some (readBuiltinPrepare before) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .dx) (.reg .bp))) (length := 2)
      code 180 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨remaining,cost,tail⟩ := bios_until_full_cpu_head instruction active observed
  exact ⟨remaining,by omega,tail⟩

/-- An arbitrary actual observation consumes TEST/JNS with recovered AF,
four low-builtin heads, four READ comparisons and MOV DX,BP. Only after those
heads force the exact entry state does the typed forward entry lemma supply
the full reader/cache/name contract. No reader child outcome is a premise.
DX becomes the reader lookahead; the runtime memory and original stack room
remain available, and the same actual first-stop remainder is preserved. -/
theorem runtime_read_bounded_until_entry {halt : State → Prop}
    {semantic : RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {arguments first rest environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom 23) arguments environment)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining,
      count=11+remaining ∧
      BiosExecutionUntil halt remaining
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before))))
        actual world after events ∧
      ReadBuiltinEntryPost (readerInput semantic) before
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) first ∧
      ReaderMachineEntry (readerInput semantic)
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) semantic.eval.world 182 ∧
      RuntimeSpareRep semantic
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) limit ∧
      ReaderSpareBytes
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) semantic.finish limit ∧
      RuntimeStackRoom semantic
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) limit reserve ∧
      (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))).regs .sp=before.regs .sp := by
  obtain ⟨auxiliary,tailCount,headerCost,headerUntil,headerCode,dispatchFrame,headerFrame,headerTarget⟩ :=
    apply_builtin_bounded_until_header (symbol := 23) parent.functionWord (by decide)
      parent.code parent.entry bounded excluded observed
  have headerWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=23 := by
    exact ((headerFrame.registers .ax (by decide)).trans
      ((congrFun dispatchFrame.registers .ax).trans parent.functionWord)).trans (by decide)
  have headerIp : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    have target := headerTarget
    simp only [if_neg (show (23 : Nat) ≠ 50 from by decide)] at target
    exact target.trans (by decide)
  have headerStack : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  obtain ⟨prepareCount,tailCost,prepareUntil,prepareCode,tailFrame,prepareIp⟩ :=
    read_builtin_bounded_until_tail headerWord headerCode headerIp
      (by simpa only [headerStack] using bounded) excluded headerUntil
  have prepareStack : (carBranch4 (builtinHeader4 (applyDispatch auxiliary before))).regs .sp=before.regs .sp :=
    (congrFun tailFrame.registers .sp).trans headerStack
  obtain ⟨remaining,prepareCost,remainder⟩ := read_builtin_prepare_bounded_until prepareCode prepareIp
    (excluded _ (by simpa only [prepareStack] using bounded)) prepareUntil
  let child := readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))
  have typed := apply_read_entry_bios (runtime_rep_read_input parent.representation.runtime)
    fetched (parent.functionWord.trans (by decide)) parent.argumentsWord parent.code parent.entry auxiliary
  have post : ReadBuiltinEntryPost (readerInput semantic) before child first := typed.2
  have pre : ReaderMachineEntry (readerInput semantic) child semantic.eval.world 182 :=
    ⟨post.representation,post.code,post.entry,post.frame.direction.trans parent.direction,
      (congrFun post.frame.segments .cs).trans parent.cs,(congrFun post.frame.segments .es).trans parent.es,
      (congrFun post.frame.segments .ss).trans parent.ss,post.frame.bx.trans parent.bx⟩
  have rep : RuntimeSpareRep semantic child limit := runtime_spare_readonly_rep parent.representation
    post.representation.evaluation post.memory post.frame.segments
  have stack : child.regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using post.frame.stack
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := reserve)
    parent.room (by omega) stack rfl
  exact ⟨auxiliary,remaining,by omega,remainder,post,pre,rep,rep.spare,room,post.frame.stack⟩

/-- READ specialization for the original caller-SP first-stop predicate. The
only source fetch is the original arguments cell; no selected reader count,
endpoint, successful run, firmware behavior or output post is assumed. -/
theorem runtime_apply_read_observed_entry {semantic : RuntimeEvalState} {before actual : State}
    {limit reserve count : Nat} {arguments first rest environment : Ptr}
    {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom 23) arguments environment)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (observed : BiosExecutionUntil
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual semantic.eval.world after events) :
    ∃ auxiliary remaining,
      count=11+remaining ∧
      BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat) remaining
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before))))
        actual semantic.eval.world after events ∧
      ReadBuiltinEntryPost (readerInput semantic) before
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) first ∧
      ReaderMachineEntry (readerInput semantic)
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) semantic.eval.world 182 ∧
      RuntimeSpareRep semantic
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) limit ∧
      ReaderSpareBytes
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) semantic.finish limit ∧
      RuntimeStackRoom semantic
        (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))) limit reserve ∧
      (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))).regs .sp=before.regs .sp := by
  have excluded : ∀ machine : State, (machine.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(machine.regs .sp).toNat) := by
    intro machine bounded stopped
    omega
  exact runtime_read_bounded_until_entry parent fetched (Nat.le_refl _) excluded observed

end SectorLisp.X86

#print axioms SectorLisp.X86.read_builtin_bounded_until_tail
#print axioms SectorLisp.X86.read_builtin_prepare_bounded_until
#print axioms SectorLisp.X86.runtime_read_bounded_until_entry
#print axioms SectorLisp.X86.runtime_apply_read_observed_entry
