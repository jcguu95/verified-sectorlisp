import SectorLisp.X86.BinaryBuiltinBranch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def binaryArgs1 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .tail) 2 st
def binaryArgs2 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .second) 1 (binaryArgs1 st)
def binaryArgs3 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .consBranch) 2 (binaryArgs2 st)

structure BinaryArgumentFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → out.regs reg = before.regs reg
  flags : out.flags = before.flags

/-- MOV276/LODSW278/JE279 retain CMP's actual flags and all memory. -/
theorem binary_arguments_frame (st : State) : BinaryArgumentFrame st (binaryArgs3 st) := by
  unfold binaryArgs3 binaryArgs2 binaryArgs1
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> refine ⟨rfl,rfl,?_,rfl⟩
  all_goals
    intro reg apartAx apartSi
    cases reg <;> simp_all [writeOperand,setReg,setIp,lodswData]

private theorem binary_arguments_ips {st : State} (entry : st.ip = 276) :
    (binaryArgs1 st).ip = 278 ∧ (binaryArgs2 st).ip = 279 ∧
    (binaryArgs3 st).ip = (if st.flags.zero then 240 else 281) := by
  have first : (binaryArgs1 st).ip = 278 := by
    simp [binaryArgs1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,entry]
  have second : (binaryArgs2 st).ip = 279 := by
    simp only [binaryArgs2,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,setIp]
    rw [first] <;> decide
  refine ⟨first,second,?_⟩
  unfold binaryArgs3
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
  have zero : (binaryArgs2 st).flags.zero = st.flags.zero := rfl
  rw [zero,second]
  cases st.flags.zero <;> decide

private theorem binary_arguments_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site))
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .atomTest) (notFalse : site ≠ .falseValue)
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded site entry actual
  exact same.trans (builtin_site_action_fixed site auxiliary st notEqual notAtom notFalse)

/-- The actual three-step argument prefix has one output for all allowed
auxiliary actions; the incoming CMP ZF selects its real CONS/EQ destination. -/
theorem binary_arguments_steps {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip = 276) :
    ArchitectureCore.Steps 3 st (binaryArgs3 st) ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = binaryArgs3 st) := by
  have code1 : RuntimeCodeLoaded (binaryArgs1 st) := code
  have code2 : RuntimeCodeLoaded (binaryArgs2 st) := code
  have ips := binary_arguments_ips entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ArchitectureCore.Step before
        (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before loaded site ip
    exact ArchitectureCore.base_step_lift ⟨false,builtin_site_step loaded site ip false⟩
  refine ⟨.succ (lift code .tail entry) (.succ (lift code1 .second ips.1)
    (.succ (lift code2 .consBranch ips.2.1) (.zero _))),?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    have same := binary_arguments_exact code .tail entry (by decide) (by decide) (by decide) first
    cases same
    cases tail with
    | succ second tail =>
      have same := binary_arguments_exact code1 .second ips.1 (by decide) (by decide) (by decide) second
      cases same
      cases tail with
      | succ third final =>
        cases final
        exact binary_arguments_exact code2 .consBranch ips.2.1 (by decide) (by decide) (by decide) third

structure BinaryArgumentEntryPost (semantic : AssemblyLisp.EvalState) (before out : State) (p q : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = (if before.flags.zero then 240 else 281)
  firstWord : out.regs .di = encodePtr p
  firstBound : PtrInHeap semantic.data.next p
  secondWord : out.regs .ax = encodePtr q
  secondBound : PtrInHeap semantic.data.next q
  frame : BinaryArgumentFrame before out

/-- Both argument words come from current represented fetches. BX=2 supplies
the real CDR field address; LODSW reads the second CAR and preserves CMP ZF. -/
theorem binary_arguments_execution {semantic : AssemblyLisp.EvalState} {st : State} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest))
    (argumentsWord : st.regs .si = encodePtr arguments) (pWord : st.regs .di = encodePtr p)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 276) :
    ArchitectureCore.Steps 3 st (binaryArgs3 st) ∧ BinaryArgumentEntryPost semantic st (binaryArgs3 st) p q ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → BinaryArgumentEntryPost semantic st actual p q) := by
  have frame := binary_arguments_frame st
  have readonly : EvalCellFrame st (binaryArgs3 st) :=
    ⟨frame.memory,frame.segments,(fun reg apartAx apartSi _ => frame.registers reg apartAx apartSi),
      congrArg (fun flags => flags.direction) frame.flags,congrArg (fun flags => flags.interrupt) frame.flags,
      congrArg (fun flags => flags.trap) frame.flags⟩
  have repOut := eval_readonly_memory rep readonly
  have codeOut : RuntimeCodeLoaded (binaryArgs3 st) := by
    intro i bounded
    simpa [frame.memory,frame.segments] using code i bounded
  have firstWords := assembly_fetch_words rep first
  have secondWords := assembly_fetch_words rep second
  have tailWord : (binaryArgs1 st).regs .si = encodePtr tail := by
    have loaded : (binaryArgs1 st).regs .si = loadWord st .ds (st.regs .bx+st.regs .si) := by
      simp [binaryArgs1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp]
    rw [loaded,bx,argumentsWord]
    simpa [add_comm] using firstWords.2.2
  have qWord : (binaryArgs3 st).regs .ax = encodePtr q := by
    have loaded : (binaryArgs3 st).regs .ax = loadWord st .ds ((binaryArgs1 st).regs .si) := by
      unfold binaryArgs3 binaryArgs2
      simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
      split <;> rfl
    rw [loaded,tailWord]
    exact secondWords.2.1
  have post : BinaryArgumentEntryPost semantic st (binaryArgs3 st) p q :=
    ⟨repOut,codeOut,(binary_arguments_ips entry).2.2,(frame.registers .di (by decide) (by decide)).trans pWord,
      firstWords.1.1,qWord,secondWords.1.1,frame⟩
  have trace := binary_arguments_steps code entry
  refine ⟨trace.1,post,?_⟩
  intro actual observed
  rw [trace.2 actual observed]
  exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.binary_arguments_frame
#print axioms SectorLisp.X86.binary_arguments_steps
#print axioms SectorLisp.X86.binary_arguments_execution
