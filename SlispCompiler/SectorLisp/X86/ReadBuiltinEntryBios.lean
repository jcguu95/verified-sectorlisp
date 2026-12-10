import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem read_builtin_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem read_builtin_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem read_builtin_branch_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact read_builtin_ip_frame st _

private theorem read_builtin_tail_frame (st : State) : PairlisControlFrame st (carBranch4 st) := by
  have first : PairlisControlFrame st (carBranch1 st) := read_builtin_compare_frame _ _ _
  have second : PairlisControlFrame (carBranch1 st) (carBranch2 st) := read_builtin_branch_frame _ _ _ _
  have third : PairlisControlFrame (carBranch2 st) (carBranch3 st) := read_builtin_compare_frame _ _ _
  have fourth : PairlisControlFrame (carBranch3 st) (carBranch4 st) := read_builtin_branch_frame _ _ _ _
  exact builtin_control_frame_trans (builtin_control_frame_trans (builtin_control_frame_trans first second) third) fourth

private theorem read_builtin_tail_ips {st : State} (word : st.regs .ax = 23) (entry : st.ip = 260) :
    (carBranch1 st).ip = 262 ∧ (carBranch2 st).ip = 264 ∧
    (carBranch3 st).ip = 266 ∧ (carBranch4 st).ip = 180 := by
  have zero1 : (carBranch1 st).flags.zero = false := by
    change ((readByteReg st .al-BitVec.ofNat 8 28) == 0) = false
    simp only [readByteReg,byteRegWord,byteRegHigh,word]
    decide
  have registers : (carBranch2 st).regs = st.regs := by
    have compared : PairlisControlFrame st (carBranch1 st) := read_builtin_compare_frame _ _ _
    have branched : PairlisControlFrame (carBranch1 st) (carBranch2 st) :=
      read_builtin_branch_frame _ _ _ _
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

private theorem read_builtin_runtime_code {st : State} (code : RuntimeCodeLoaded st) (site : BuiltinSite) :
    RuntimeCodeLoaded (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st) := by
  have frame := builtin_site_memory_frame site false st
  intro i bound
  simpa [frame.1,frame.2] using code i bound

private theorem read_builtin_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Actual PRINT comparison is untaken and READ comparison is taken,
reaching Read180 in four CPU instructions with no recursive result premise. -/
theorem read_builtin_tail_runtime {st : State} (word : st.regs .ax = 23)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 4 st (carBranch4 st) ∧ (carBranch4 st).ip = 180 := by
  have ips := read_builtin_tail_ips word entry
  have code1 : RuntimeCodeLoaded (carBranch1 st) := read_builtin_runtime_code code .printCompare
  have code2 : RuntimeCodeLoaded (carBranch2 st) := read_builtin_runtime_code code1 .printBranch
  have code3 : RuntimeCodeLoaded (carBranch3 st) := read_builtin_runtime_code code2 .readCompare
  exact ⟨.succ ⟨false,builtin_site_step code .printCompare entry false⟩
    (.succ ⟨false,builtin_site_step code1 .printBranch ips.1 false⟩
      (.succ ⟨false,builtin_site_step code2 .readCompare ips.2.1 false⟩
        (.succ ⟨false,builtin_site_step code3 .readBranch ips.2.2.1 false⟩ (.zero _)))),ips.2.2.2⟩

/-- READ uses the low byte of the raw BP cache as its starting lookahead.
The Apply caller original DX need not already contain that byte. -/
structure ReadBuiltinInputRep (reader : AssemblyReader.ReaderState) (st : State) : Prop where
  evaluation : EvalMemoryRep reader.eval st
  symbols : SymbolScanRep st 0 reader.records reader.finish
  cachePending : reader.pending = BitVec.ofNat 8 reader.eval.cache.toNat

/-- Actual MOV DX,BP at180, before the Read182 CALL. -/
def readBuiltinPrepare (st : State) := execute (.mov (.reg .dx) (.reg .bp)) 2 st

private structure ReadBuiltinPrepareFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .dx → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem read_builtin_prepare_frame (st : State) : ReadBuiltinPrepareFrame st (readBuiltinPrepare st) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apart
  simp [readBuiltinPrepare,execute,readOperand,writeOperand,setReg,setIp,apart]

private theorem read_builtin_prepare_certificate (suffix : List Nat) :
    RuntimeCore.decode ([137,234]++suffix) =
      some (.base (.base (.core (.mov (.reg .dx) (.reg .bp)))),2) := by
  cases suffix <;> rfl

theorem read_builtin_prepare_runtime {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip = 180) :
    RuntimeCore.Step st (readBuiltinPrepare st) := by
  refine ⟨false,?_⟩
  exact RuntimeCore.runtime_step_window code 180 2 entry (by decide) (by decide)
    (instruction := .base (.base (.core (.mov (.reg .dx) (.reg .bp))))) (length := 2)
    read_builtin_prepare_certificate false

private theorem read_builtin_prepare_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (readBuiltinPrepare st) := by
  have frame := read_builtin_prepare_frame st
  refine ⟨?_,?_,(frame.registers .bp (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (frame.registers .cx (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr defined

structure ReadBuiltinEntryPost (reader : AssemblyReader.ReaderState) (before out : State) (first : Ptr) : Prop where
  representation : AssemblyReaderRep reader out reader.eval.world
  code : RuntimeCodeLoaded out
  entry : out.ip = 182
  firstWord : out.regs .di = encodePtr first
  memory : out.memory = before.memory
  frame : ApplyTailFrame reader.eval reader.eval before out

/-- Full actual Apply334 to Read182 prefix. The represented name table,
lookahead, cache, heap and original caller frame are transported through all
eleven CPU instructions; no READ result or BIOS behavior is assumed. -/
theorem apply_read_entry_bios {reader : AssemblyReader.ReaderState} {st : State} {arguments first rest : Ptr}
    (rep : ReadBuiltinInputRep reader st)
    (cell : AssemblyLisp.fetch reader.eval arguments = some (first,rest))
    (operatorWord : st.regs .ax = 23) (argumentsWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (auxiliary : Bool) :
    let out := readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))
    BiosExecution 11 st out reader.eval.world reader.eval.world [] ∧
      ReadBuiltinEntryPost reader st out first := by
  have dispatch := apply_dispatch_tail_frame rep.evaluation code auxiliary
  have control := apply_dispatch_frame auxiliary st
  have dispatchIp := apply_atom_dispatch_ip (symbol := 23) operatorWord (by decide) entry auxiliary
  obtain ⟨headerTrace,headerRep,headerCode,headerIp,firstWord,firstBound,headerFrame,headerExact⟩ :=
    builtin_header_execution dispatch.representation cell (symbol := 23)
      ((congrFun control.registers .ax).trans operatorWord) (by decide)
      ((congrFun control.registers .si).trans argumentsWord) dispatch.code dispatchIp
  have tailIp : (builtinHeader4 (applyDispatch auxiliary st)).ip = 260 := by simpa using headerIp
  have tailWord : (builtinHeader4 (applyDispatch auxiliary st)).regs .ax = 23 :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun control.registers .ax).trans operatorWord)
  have tail := read_builtin_tail_runtime tailWord headerCode tailIp
  have tailFrame := read_builtin_tail_frame (builtinHeader4 (applyDispatch auxiliary st))
  have tailApply := builtin_control_apply_tail_frame headerRep headerCode tailFrame
  have preparedFrame := read_builtin_prepare_frame (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))
  have preparedRep := read_builtin_prepare_eval_memory tailApply.representation
  have preparedCode : RuntimeCodeLoaded (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))) := by
    intro i bound
    simpa [preparedFrame.memory,preparedFrame.segments] using tailApply.code i bound
  have preparedIp : (readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))).ip = 182 := by
    change (carBranch4 (builtinHeader4 (applyDispatch auxiliary st))).ip+2=182
    rw [tail.2]
    rfl
  have memory := preparedFrame.memory.trans (tailFrame.memory.trans (headerFrame.memory.trans control.memory))
  have segments := preparedFrame.segments.trans (tailFrame.segments.trans (headerFrame.segments.trans control.segments))
  let out := readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))
  have frame : ApplyTailFrame reader.eval reader.eval st out := by
    refine ⟨preparedRep,preparedCode,?_,?_,segments,?_,?_,?_,?_,Nat.le_refl _,?_⟩
    · exact (preparedFrame.registers .sp (by decide)).trans ((congrFun tailFrame.registers .sp).trans ((headerFrame.registers .sp (by decide)).trans dispatch.stack))
    · exact (preparedFrame.registers .bx (by decide)).trans ((congrFun tailFrame.registers .bx).trans ((headerFrame.registers .bx (by decide)).trans dispatch.bx))
    · exact preparedFrame.direction.trans (tailFrame.direction.trans (headerFrame.direction.trans control.direction))
    · exact preparedFrame.interrupt.trans (tailFrame.interrupt.trans (headerFrame.interrupt.trans control.interrupt))
    · exact preparedFrame.trap.trans (tailFrame.trap.trans (headerFrame.trap.trans control.trap))
    · intro offset above bounded
      unfold loadWord
      rw [memory,segments]
    · intro address old
      rfl
  have outMemory : out.memory = st.memory := memory
  have outSegments : out.segments = st.segments := segments
  have symbols : SymbolScanRep out 0 reader.records reader.finish := by
    refine ⟨rep.symbols.chain,?_,?_,rep.symbols.bounded⟩
    · intro offset name member
      have named := rep.symbols.names offset name member
      refine ⟨⟨named.1.bound,named.1.nonzero,?_,?_⟩,named.2⟩
      · intro i inside
        simpa only [outMemory,outSegments] using named.1.bytes i inside
      · simpa only [outMemory,outSegments] using named.1.terminator
    · simpa only [outMemory,outSegments] using rep.symbols.terminal
  have dx : out.regs .dx = (carBranch4 (builtinHeader4 (applyDispatch auxiliary st))).regs .bp := by
    simp [out,readBuiltinPrepare,execute,readOperand,writeOperand,setReg,setIp]
  have bp : (carBranch4 (builtinHeader4 (applyDispatch auxiliary st))).regs .bp = reader.eval.cache :=
    (congrFun tailFrame.registers .bp).trans ((headerFrame.registers .bp (by decide)).trans
      ((congrFun control.registers .bp).trans rep.evaluation.cache))
  have pending : readByteReg out .dl = reader.pending := by
    simpa [readByteReg,byteRegWord,byteRegHigh,dx,bp] using rep.cachePending.symm
  have preparedStep := read_builtin_prepare_runtime tailApply.code tail.2
  have suffix : RuntimeCore.Steps 5 (builtinHeader4 (applyDispatch auxiliary st)) out :=
    read_builtin_runtime_append tail.1 (.succ preparedStep (.zero _))
  have runtime := read_builtin_runtime_append
    (apply_builtin_header_runtime (symbol := 23) operatorWord (by decide) code entry auxiliary) suffix
  exact ⟨bios_execution_base_steps runtime reader.eval.world,
    ⟨⟨preparedRep,symbols,pending,rfl⟩,preparedCode,preparedIp,
      (preparedFrame.registers .di (by decide)).trans ((congrFun tailFrame.registers .di).trans firstWord),memory,frame⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.read_builtin_tail_runtime
#print axioms SectorLisp.X86.read_builtin_prepare_runtime
#print axioms SectorLisp.X86.apply_read_entry_bios
