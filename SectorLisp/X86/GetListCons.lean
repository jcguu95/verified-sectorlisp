import SectorLisp.X86.GetListSites
import SectorLisp.X86.EvlisCons

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- The pinned302 JMP enters shared xCons239. Its following POP/Cons
instructions are the same already-proved physical allocation procedure. -/
def getListJoin (st : State) := setIp st (st.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65471)

private theorem get_list_join_execute (auxiliary : Bool) (st : State) :
    RuntimeCore.execute auxiliary (getListSiteInstruction .join) 2 st=getListJoin st := by
  have displacement : signedByte 191=BitVec.ofNat 16 65471 := by decide
  simp only [getListSiteInstruction,RuntimeCore.execute,displacement,getListJoin]

def getListCons (st : State) := evlisCons (getListJoin st)

abbrev GetListConsPost (semantic : AssemblyLisp.EvalState) (before out : State) (headValue tailValues : Ptr) : Prop :=
  EvlisConsPost semantic before out headValue tailValues

private theorem get_list_join_rep {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (getListJoin st) := by
  constructor
  · refine ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,getListJoin,setIp] using rep.heap.encoded address car cdr found
  · simpa only [AtomicFieldsRep,MachineCell,loadWord,getListJoin,setIp] using rep.atomic
  · exact rep.cache

private theorem get_list_cons_post_transport {semantic : AssemblyLisp.EvalState} {before out : State}
    {headValue tailValues : Ptr} (post : EvlisConsPost semantic (getListJoin before) out headValue tailValues) :
    GetListConsPost semantic before out headValue tailValues := by
  refine ⟨post.representation,post.code,post.resultWord,post.resultBound,?_,?_,?_,?_,?_,?_,?_,post.oldHeap⟩
  · simpa only [loadWord,getListJoin,setIp] using post.returned
  · simpa only [getListJoin,setIp] using post.stack
  · simpa only [getListJoin,setIp] using post.environment
  · simpa only [getListJoin,setIp] using post.bx
  · simpa only [getListJoin,setIp] using post.segments
  · simpa only [getListJoin,setIp] using post.flags
  · simpa only [loadWord,getListJoin,setIp] using post.callerWords

/-- Actual302 JMP plus shared POP/Cons takes eight CPU instructions.
Saved head pointer identity and recursive tail pointer identity determine
one represented semantic allocation. Initial heap/stack bounds derive all
physical stores and caller-word preservation; no allocated post is supplied. -/
theorem get_list_cons_execution {semantic : AssemblyLisp.EvalState} {st : State} {headValue tailValues : Ptr}
    (rep : EvalMemoryRep semantic st) (savedHead : loadWord st .ss (st.regs .sp)=encodePtr headValue)
    (tailWord : st.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue) (tailBound : PtrInHeap semantic.data.next tailValues)
    (code : RuntimeCodeLoaded st) (entry : st.ip=302) (room : semantic.data.next+1<8192)
    (bx : st.regs .bx=2) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768) (world : BiosWorld) :
    ArchitectureCore.Steps 8 st (getListCons st) ∧ BiosExecution 8 st (getListCons st) world world [] ∧
      GetListConsPost semantic st (getListCons st) headValue tailValues ∧
      (∀ actual, ArchitectureCore.Steps 8 st actual → GetListConsPost semantic st actual headValue tailValues) := by
  have joinedRep := get_list_join_rep rep
  have joinedCode : RuntimeCodeLoaded (getListJoin st) := by
    simpa only [RuntimeCodeLoaded,getListJoin,setIp] using code
  have joinedEntry : (getListJoin st).ip=239 := by
    change st.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65471=239
    rw [entry]
    decide
  have joinedHead : loadWord (getListJoin st) .ss ((getListJoin st).regs .sp)=encodePtr headValue := by
    simpa only [loadWord,getListJoin,setIp] using savedHead
  have suffix := evlis_cons_execution joinedRep joinedHead tailWord headBound tailBound joinedCode joinedEntry
    room bx cs ss lower upper
  have first := get_list_site_step code .join entry false
  simp only [getListSiteLength] at first
  rw [get_list_join_execute] at first
  have runtime : RuntimeCore.Steps 8 st (getListCons st) :=
    .succ ⟨false,first⟩
      (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift suffix.1))
  have bios := bios_execution_base_steps runtime world
  have post := get_list_cons_post_transport suffix.2.2.1
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,post,?_⟩
  intro actual observed
  cases observed with
  | succ first rest =>
    obtain ⟨auxiliary,same⟩ := get_list_site_actual code .join entry first
    have fixed : RuntimeCore.execute auxiliary (getListSiteInstruction .join) 2 st=getListJoin st := get_list_join_execute auxiliary st
    simp only [getListSiteLength] at same
    rw [fixed] at same
    cases same
    exact get_list_cons_post_transport (suffix.2.2.2 actual rest)

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_cons_execution
