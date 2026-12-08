import SectorLisp.X86.ReaderCallerReturnBoundary
import SectorLisp.X86.GetListConsCallerReturn

namespace SectorLisp.X86

/-- Operational caller boundaries retain the original strict return goal.
All counts and allocation posts below come from the same actual observation;
no endpoint oracle or global exact/strict predicate equivalence is used. -/



/-- Any finite actual Cons240 first-caller-return takes exactly the six real
instructions and returns cons6. The actual two heap stores preserve each
later opcode by initial ConsSpace. SP stays at the input caller depth through
XCHG/store/store/LEA/XCHG, then the fetched RET reaches the caller boundary.
No supplied suffix budget, output frame or BIOS event sequence is required. -/
theorem cons_boundary_until_return {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt)
    (code : RuntimeCodeLoaded st) (entry : st.ip=240) (space : ConsSpace st)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=6 ∧ out=cons6 st ∧ after=world ∧ events=[] := by
  obtain ⟨l1,l2,l3,l4,l5,l6⟩ := cons_runtime_loaded code space
  have ip1 : (cons1 st).ip=242 := by x86_cons_simp; rw [entry]; rfl
  have ip2 : (cons2 st).ip=244 := by x86_cons_simp; rw [entry]; rfl
  have ip3 : (cons3 st).ip=246 := by x86_cons_simp; rw [entry]; rfl
  have ip4 : (cons4 st).ip=249 := by x86_cons_simp; rw [entry]; rfl
  have ip5 : (cons5 st).ip=250 := by x86_cons_simp; rw [entry]; rfl
  have s0 : FullCore.step st=some (cons1 st) :=
    FullCore.core_step_lift (step_runtime_loaded code 240 entry (by decide) cons_window_0)
  have s1 : FullCore.step (cons1 st)=some (cons2 st) :=
    FullCore.core_step_lift (step_runtime_loaded l1 242 ip1 (by decide) cons_window_1)
  have s2 : FullCore.step (cons2 st)=some (cons3 st) :=
    FullCore.core_step_lift (step_runtime_loaded l2 244 ip2 (by decide) cons_window_2)
  have s3 : FullCore.step (cons3 st)=some (cons4 st) :=
    FullCore.core_step_lift (step_runtime_loaded l3 246 ip3 (by decide) cons_window_3)
  have s4 : FullCore.step (cons4 st)=some (cons5 st) :=
    FullCore.core_step_lift (step_runtime_loaded l4 249 ip4 (by decide) cons_window_4)
  have s5 : FullCore.step (cons5 st)=some (cons6 st) :=
    FullCore.core_step_lift (step_runtime_loaded l5 250 ip5 (by decide) cons_window_5)
  have active0 := reader_caller_boundary_same_active boundary stack
  have active1 : ¬halt (cons1 st) :=
    reader_caller_boundary_same_active boundary (show (cons1 st).regs .sp=original.regs .sp from stack)
  have active2 : ¬halt (cons2 st) :=
    reader_caller_boundary_same_active boundary (show (cons2 st).regs .sp=original.regs .sp from stack)
  have active3 : ¬halt (cons3 st) :=
    reader_caller_boundary_same_active boundary (show (cons3 st).regs .sp=original.regs .sp from stack)
  have active4 : ¬halt (cons4 st) :=
    reader_caller_boundary_same_active boundary (show (cons4 st).regs .sp=original.regs .sp from stack)
  have active5 : ¬halt (cons5 st) :=
    reader_caller_boundary_same_active boundary (show (cons5 st).regs .sp=original.regs .sp from stack)
  obtain ⟨n1,cost0,tail0⟩ := bios_until_full_cpu_head s0 active0 run
  obtain ⟨n2,cost1,tail1⟩ := bios_until_full_cpu_head s1 active1 tail0
  obtain ⟨n3,cost2,tail2⟩ := bios_until_full_cpu_head s2 active2 tail1
  obtain ⟨n4,cost3,tail3⟩ := bios_until_full_cpu_head s3 active3 tail2
  obtain ⟨n5,cost4,tail4⟩ := bios_until_full_cpu_head s4 active4 tail3
  obtain ⟨n6,cost5,tail5⟩ := bios_until_full_cpu_head s5 active5 tail4
  have stopped : halt (cons6 st) := boundary.stopped _ (by
    rw [cons6_regs,stack])
  obtain ⟨remainingZero,sameOut,sameWorld,empty⟩ := bios_until_at_stop tail5 stopped
  exact ⟨by omega,sameOut.symm,sameWorld.symm,empty⟩




/-- Actual302 JMP/xCons POP/Cons first-caller-return is exactly eight CPU
instructions. The saved head and actual recursive tail word determine the
new represented cons cell. Its full allocation/caller frame comes from the
existing fetched eight-step theorem after this same run's budget and output
are derived. No supplied suffix length, successful allocated post, desired
return IP or BIOS event sequence is required. -/
theorem get_list_cons_boundary_return {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {original st out : State} {world after : BiosWorld} {count : Nat}
    {events : List BiosEvent} {headValue tailValues : Ptr}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (savedHead : loadWord st .ss (st.regs .sp)=encodePtr headValue)
    (tailWord : st.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue) (tailBound : PtrInHeap semantic.data.next tailValues)
    (code : RuntimeCodeLoaded st) (entry : st.ip=302) (room : semantic.data.next+1<8192)
    (bx : st.regs .bx=2) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=8 ∧ out=getListCons st ∧ after=world ∧ events=[] ∧
      GetListConsPost semantic st out headValue tailValues := by
  have active := reader_caller_boundary_saved_active boundary covered stack
  obtain ⟨auxiliary,n1,cost0,tail0⟩ := get_list_until_cpu_head code .join entry
    (reader_boundary_until_nonempty active run) run
  have fixed : RuntimeCore.execute auxiliary (getListSiteInstruction .join)
      (getListSiteLength .join) st=getListJoin st := by
    have displacement : signedByte 191=BitVec.ofNat 16 65471 := by decide
    simp only [getListSiteInstruction,getListSiteLength,RuntimeCore.execute,displacement,getListJoin]
  rw [fixed] at tail0
  have joinedCode : RuntimeCodeLoaded (getListJoin st) := by
    simpa only [RuntimeCodeLoaded,getListJoin,setIp] using code
  have joinedEntry : (getListJoin st).ip=239 := by
    change st.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65471=239
    rw [entry]
    decide
  have joinedRep : EvalMemoryRep semantic (getListJoin st) := by
    constructor
    · refine ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr found
      simpa only [MachineCell,loadWord,getListJoin,setIp] using rep.heap.encoded address car cdr found
    · simpa only [AtomicFieldsRep,MachineCell,loadWord,getListJoin,setIp] using rep.atomic
    · exact rep.cache
  have joinedStack : (getListJoin st).regs .sp=original.regs .sp-2 := stack
  have popStep : FullCore.step (getListJoin st)=some (evlisConsPop (getListJoin st)) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di)) (length := 1)
      joinedCode 239 1 joinedEntry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨n2,cost1,tail1⟩ := bios_until_full_cpu_head popStep
    (reader_caller_boundary_saved_active boundary covered joinedStack) tail0
  have popRep := evlis_cons_pop_rep joinedRep
  have popCode : RuntimeCodeLoaded (evlisConsPop (getListJoin st)) := joinedCode
  have popEntry : (evlisConsPop (getListJoin st)).ip=240 := by
    change (getListJoin st).ip+1=240
    rw [joinedEntry]
    rfl
  have popStack : (evlisConsPop (getListJoin st)).regs .sp=original.regs .sp := by
    change st.regs .sp+2=original.regs .sp
    rw [stack]
    exact intern_saved_stack_pop _
  have popStackNat : ((evlisConsPop (getListJoin st)).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    change (st.regs .sp+2).toNat=(st.regs .sp).toNat+2
    have bounded := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have layout := machineHeap_cons_layout popRep.heap room cs ss bx
    (by rw [popStackNat]; omega) (by rw [popStackNat]; omega)
  obtain ⟨count2,outSame,worldSame,empty⟩ :=
    cons_boundary_until_return boundary popCode popEntry (cons_space_of_layout layout) popStack tail1
  have countSame : count=8 := by omega
  have exactOut : out=getListCons st := outSame
  have actualSteps : ArchitectureCore.Steps 8 st out := by
    rw [← countSame]
    exact bios_until_steps run
  have allocation := get_list_cons_execution rep savedHead tailWord headBound tailBound
    code entry room bx cs ss lower upper world
  have post := allocation.2.2.2 out actualSteps
  exact ⟨countSame,exactOut,worldSame,empty,post⟩


end SectorLisp.X86

#print axioms SectorLisp.X86.cons_boundary_until_return
#print axioms SectorLisp.X86.get_list_cons_boundary_return
