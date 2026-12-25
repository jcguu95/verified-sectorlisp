import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.PrintArgumentsMachineForward

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

private theorem print_builtin_branch_frame (st : State) (condition : Condition) (offset : Word) :
    PairlisControlFrame st (execute (.branch condition offset) 2 st) := by
  simp only [execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem print_builtin_tail_frame (st : State) : PairlisControlFrame st (carBranch2 st) := by
  have first : PairlisControlFrame st (carBranch1 st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact builtin_control_frame_trans first (print_builtin_branch_frame (carBranch1 st) _ _)

private theorem print_builtin_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Actual CMP260 and JE262 select PRINT159 from raw AX28. -/
theorem print_builtin_tail_runtime {before : State} (word : before.regs .ax=28)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCore.Steps 2 before (carBranch2 before) ∧ (carBranch2 before).ip=159 := by
  have zero : (carBranch1 before).flags.zero=true := by
    change ((readByteReg before .al-BitVec.ofNat 8 28) == 0)=true
    simp only [readByteReg,byteRegWord,byteRegHigh,word]
    decide
  have comparedIp : (carBranch1 before).ip=262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      execute,setIp]
    rw [entry] <;> simp [byteAluData,setIp] <;> decide
  have target : (carBranch2 before).ip=159 := by
    unfold carBranch2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      execute,conditionHolds,zero,setIp]
    rw [comparedIp] <;> simp [byteAluData,setIp] <;> decide
  have comparedCode : RuntimeCodeLoaded (carBranch1 before) := code
  exact ⟨.succ ⟨false,builtin_site_step code .printCompare entry false⟩
    (.succ ⟨false,builtin_site_step comparedCode .printBranch comparedIp false⟩ (.zero _)),target⟩

def printBuiltinEntry (auxiliary : Bool) (before : State) : State :=
  carBranch2 (builtinHeader4 (applyDispatch auxiliary before))

/-- The header unconditionally fetches first into DI; even a NIL marker
requires its actual represented atomic fields, rather than a CAR(NIL) rule. -/
structure PrintBuiltinEntryPost (semantic : AssemblyLisp.EvalState) (before out : State) (first : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip=159
  firstWord : out.regs .di=encodePtr first
  firstBound : PtrInHeap semantic.data.next first
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Apply334 dispatch, builtin header and PRINT comparison execute eight
CPU-only instructions. First argument, raw registers, full evaluator memory
and original caller frame are derived before any teletype execution. -/
theorem apply_print_entry_bios {semantic : AssemblyLisp.EvalState} {before : State}
    {arguments first rest : Ptr} (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecution 8 before (printBuiltinEntry auxiliary before) world world [] ∧
    PrintBuiltinEntryPost semantic before (printBuiltinEntry auxiliary before) first := by
  have dispatch := apply_dispatch_tail_frame rep code auxiliary
  have control := apply_dispatch_frame auxiliary before
  have dispatchIp := apply_atom_dispatch_ip (symbol := 28) operatorWord (by decide) entry auxiliary
  obtain ⟨headerTrace,headerRep,headerCode,headerIp,firstWord,firstBound,headerFrame,headerExact⟩ :=
    builtin_header_execution dispatch.representation cell (symbol := 28)
      ((congrFun control.registers .ax).trans operatorWord) (by decide)
      ((congrFun control.registers .si).trans argumentsWord) dispatch.code dispatchIp
  have tailIp : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by simpa using headerIp
  have tailWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=28 :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun control.registers .ax).trans operatorWord)
  have tail := print_builtin_tail_runtime tailWord headerCode tailIp
  have tailFrame := print_builtin_tail_frame (builtinHeader4 (applyDispatch auxiliary before))
  have tailApply := builtin_control_apply_tail_frame headerRep headerCode tailFrame
  have registers : ∀ reg, reg ≠ .di → (printBuiltinEntry auxiliary before).regs reg=before.regs reg := by
    intro reg notDi
    exact (congrFun tailFrame.registers reg).trans
      ((headerFrame.registers reg notDi).trans (congrFun control.registers reg))
  have runtime := print_builtin_runtime_append
    (apply_builtin_header_runtime (symbol := 28) operatorWord (by decide) code entry auxiliary) tail.1
  exact ⟨bios_execution_base_steps runtime world,
    ⟨tailApply.representation,tailApply.code,tail.2,(congrFun tailFrame.registers .di).trans firstWord,firstBound,
      tailFrame.memory.trans (headerFrame.memory.trans control.memory),
      tailFrame.segments.trans (headerFrame.segments.trans control.segments),registers,
      tailFrame.direction.trans (headerFrame.direction.trans control.direction),
      tailFrame.interrupt.trans (headerFrame.interrupt.trans control.interrupt),
      tailFrame.trap.trans (headerFrame.trap.trans control.trap)⟩⟩

/-- The actual eight-step prefix transports every finite print resource
and all terminating NUL bytes to159; it makes no child-resource assumption. -/
theorem print_builtin_entry_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {reserve : Nat} {before out : State} {first : Ptr}
    (resources : PrintMachineResources context semantic names reserve before)
    (post : PrintBuiltinEntryPost semantic before out first) :
    PrintMachineResources context semantic names reserve out := by
  have bx := post.registers .bx (by decide)
  have contextRep : PrintContextRep context out := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  refine ⟨post.code,post.representation.heap,(congrFun post.segments .cs).trans resources.cs,
    (congrFun post.segments .ss).trans resources.ss,post.direction.trans resources.direction,
    bx.trans resources.bx,contextRep,?_,?_,?_⟩
  · rw [post.registers .sp (by decide)]
    exact resources.lower
  · rw [post.registers .sp (by decide)]
    exact resources.upper
  · intro offset name lookup
    have original := resources.symbols offset name lookup
    refine ⟨?_,?_⟩
    · apply symbolName_frame original.1
      intro i inside
      rw [post.segments,post.memory]
    · rw [post.registers .sp (by decide)]
      exact original.2

end SectorLisp.X86

#print axioms SectorLisp.X86.print_builtin_tail_runtime
#print axioms SectorLisp.X86.apply_print_entry_bios
#print axioms SectorLisp.X86.print_builtin_entry_resources
