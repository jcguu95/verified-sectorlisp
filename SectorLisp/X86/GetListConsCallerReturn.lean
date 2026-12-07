import SectorLisp.X86.GetListCons
import SectorLisp.X86.ConsUntilCallerReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Actual302 JMP/xCons POP/Cons first-caller-return is exactly eight CPU
instructions. The saved head and actual recursive tail word determine the
new represented cons cell. Its full allocation/caller frame comes from the
existing fetched eight-step theorem after this same run's budget and output
are derived. No supplied suffix length, successful allocated post, desired
return IP or BIOS event sequence is required. -/
theorem get_list_cons_caller_return {semantic : AssemblyLisp.EvalState}
    {original st out : State} {world after : BiosWorld} {count : Nat}
    {events : List BiosEvent} {headValue tailValues : Ptr}
    (rep : EvalMemoryRep semantic st) (savedHead : loadWord st .ss (st.regs .sp)=encodePtr headValue)
    (tailWord : st.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue) (tailBound : PtrInHeap semantic.data.next tailValues)
    (code : RuntimeCodeLoaded st) (entry : st.ip=302) (room : semantic.data.next+1<8192)
    (bx : st.regs .bx=2) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=8 ∧ out=getListCons st ∧ after=world ∧ events=[] ∧
      GetListConsPost semantic st out headValue tailValues := by
  have active := intern_caller_saved_stack_active stack
  obtain ⟨auxiliary,n1,cost0,tail0⟩ := get_list_until_cpu_head code .join entry
    (intern_caller_run_nonempty active run) run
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
    (intern_caller_saved_stack_active joinedStack) tail0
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
    cons_until_caller_return popCode popEntry (cons_space_of_layout layout) popStack tail1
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

#print axioms SectorLisp.X86.get_list_cons_caller_return
