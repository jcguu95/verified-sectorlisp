import SectorLisp.X86.EvalGcProcedureBudget
import SectorLisp.AssemblyCarFirstGc

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual seven CPU instructions from Apply return440 to GC448. -/
theorem eval_gc_padding_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 440) :
    RuntimeCore.Steps 7 st (evalGcPadding7 st) := by
  have frame1 := eval_gc_padding_action_frame .nop0 st
  have code1 : RuntimeCodeLoaded (evalGcPadding1 st) := by
    have preserved : EvalGcPaddingFrame st (evalGcPadding1 st) := frame1
    intro j bound
    simpa only [preserved.memory,preserved.segments] using loaded j bound
  have ip1 : (evalGcPadding1 st).ip = 441 := by
    change st.ip+1 = _
    rw [entry]
    rfl
  have frame2 := eval_gc_padding_action_frame .nop1 (evalGcPadding1 st)
  have code2 : RuntimeCodeLoaded (evalGcPadding2 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding1 st) (evalGcPadding2 st) := frame2
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code1 j bound
  have ip2 : (evalGcPadding2 st).ip = 442 := by
    change (evalGcPadding1 st).ip+1 = _
    rw [ip1]
    rfl
  have frame3 := eval_gc_padding_action_frame .nop2 (evalGcPadding2 st)
  have code3 : RuntimeCodeLoaded (evalGcPadding3 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding2 st) (evalGcPadding3 st) := frame3
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code2 j bound
  have ip3 : (evalGcPadding3 st).ip = 443 := by
    change (evalGcPadding2 st).ip+1 = _
    rw [ip2]
    rfl
  have frame4 := eval_gc_padding_action_frame .nop3 (evalGcPadding3 st)
  have code4 : RuntimeCodeLoaded (evalGcPadding4 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding3 st) (evalGcPadding4 st) := frame4
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code3 j bound
  have ip4 : (evalGcPadding4 st).ip = 444 := by
    change (evalGcPadding3 st).ip+1 = _
    rw [ip3]
    rfl
  have frame5 := eval_gc_padding_action_frame .nop4 (evalGcPadding4 st)
  have code5 : RuntimeCodeLoaded (evalGcPadding5 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding4 st) (evalGcPadding5 st) := frame5
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code4 j bound
  have ip5 : (evalGcPadding5 st).ip = 445 := by
    change (evalGcPadding4 st).ip+1 = _
    rw [ip4]
    rfl
  have frame6 := eval_gc_padding_action_frame .nop5 (evalGcPadding5 st)
  have code6 : RuntimeCodeLoaded (evalGcPadding6 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding5 st) (evalGcPadding6 st) := frame6
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code5 j bound
  have ip6 : (evalGcPadding6 st).ip = 446 := by
    change (evalGcPadding5 st).ip+1 = _
    rw [ip5]
    rfl
  have frame7 := eval_gc_padding_action_frame .adjustDl (evalGcPadding6 st)
  have code7 : RuntimeCodeLoaded (evalGcPadding7 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding6 st) (evalGcPadding7 st) := frame7
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code6 j bound
  have ip7 : (evalGcPadding7 st).ip = 448 := by
    change (evalGcPadding6 st).ip+2 = _
    rw [ip6]
    rfl
  have action1 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step loaded .nop0 entry false⟩
  have action2 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code1 .nop1 ip1 false⟩
  have action3 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code2 .nop2 ip2 false⟩
  have action4 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code3 .nop3 ip3 false⟩
  have action5 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code4 .nop4 ip4 false⟩
  have action6 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code5 .nop5 ip5 false⟩
  have action7 : RuntimeCore.Step _ _ := ⟨false,eval_gc_padding_step code6 .adjustDl ip6 false⟩
  exact .succ action1 (.succ action2 (.succ action3 (.succ action4 (.succ action5 (.succ action6 (.succ action7 (.zero _)))))))

/-- Real padding plus existing whole collector BIOS execution; original Eval
post follows from the actual endpoint, not a supplied output invariant. -/
theorem eval_application_gc_bios {input current : AssemblyLisp.EvalState} {before st : State}
    {root environment : Ptr} {v : Value} {symbolEnd : Nat}
    {r : CopyResult}
    (copyRun : copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next root = some r)
    (pre : EvalApplicationGcPre input current before st root environment)
    (valid : HeapInvariant current.data.heap current.data.next) (value : Represents current.data.heap root v)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (es : before.segments .es = 0x7c0) (bx : before.regs .bx = 2) (forward : before.flags.direction = false)
    (originalLower : 520 ≤ (before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : current.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, current.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ out : State,
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      BiosExecution (23+23*(r.next-current.data.next)) st out current.world current.world [] ∧
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated := by
  have frame := eval_gc_padding_frame st
  have padding := eval_gc_padding_execution pre.code pre.ip
  have preparedRep := eval_gc_padding_eval_memory pre.representation
  have preparedCode : RuntimeCodeLoaded (evalGcPadding7 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using pre.code i bound
  have preparedStack := frame.registers .sp (by decide)
  have preparedMark : loadWord (evalGcPadding7 st) .ss ((evalGcPadding7 st).regs .sp) = encodeCell input.data.next := by
    simpa [loadWord,frame.memory,frame.segments,preparedStack] using pre.savedMark
  have actualCs := (congrFun pre.segments .cs).trans cs
  have actualSs := (congrFun pre.segments .ss).trans ss
  have actualEs := (congrFun pre.segments .es).trans es
  obtain ⟨out,trace,logical,represented,result,resultBound,tree,agree,returned,environment,stackResult,
    outsideFrame,segments,direction,registers,gcBios,allGc⟩ :=
    gc_collection_uniform_execution copyRun preparedRep.heap valid.ordered value pre.heapOrder preparedCode padding.2.1
      ((congrFun frame.segments .cs).trans actualCs) ((congrFun frame.segments .ss).trans actualSs)
      ((congrFun frame.segments .es).trans actualEs) ((frame.registers .bx (by decide)).trans (pre.bx.trans bx))
      (frame.direction.trans (pre.direction.trans forward)) ((frame.registers .ax (by decide)).trans pre.rootWord)
      pre.rootBound preparedMark (by rw [preparedStack]; exact stack)
      (by rw [preparedStack]; exact stackUpper) capacity current.world
  have combined := bios_execution_append
    (bios_execution_base_steps (eval_gc_padding_runtime pre.code pre.ip) current.world) gcBios
  have bios : BiosExecution (23+23*(r.next-current.data.next)) st out current.world current.world [] := by
    simpa only [List.nil_append,show 7+(16+23*(r.next-current.data.next))=23+23*(r.next-current.data.next) from by omega]
      using combined
  obtain ⟨provedOut,steps,post,environmentLive,treeResult,collection,allActual⟩ :=
    eval_application_gc_uniform_procedure copyRun pre valid value cs ss es bx forward originalLower
      stack stackUpper capacity fields floor
  exact ⟨out,bios,allActual out (bios_execution_steps bios)⟩

/-- Fixed car-first profile agrees with the real collector output identity. -/
theorem eval_application_gc_car_first_bios {input current : AssemblyLisp.EvalState} {before st : State}
    {root environment outputRoot : Ptr} {v : Value} {symbolEnd outputNext : Nat} {outputHeap : Heap}
    (profile : AssemblyLisp.CarFirstHeapCollect input.data.next current.data.heap current.data.next root
      outputHeap outputNext outputRoot)
    (pre : EvalApplicationGcPre input current before st root environment)
    (valid : HeapInvariant current.data.heap current.data.next) (value : Represents current.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : current.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, current.atomicFields symbol=some (car,cdr) →
      symbol+3<symbolEnd ∧ OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (floor : symbolEnd≤(st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ out : State, BiosExecution (23+23*(outputNext-input.data.next)) st out current.world current.world [] ∧
      EvalProcedurePost input (AssemblyLisp.collect current outputHeap outputNext) before out outputRoot := by
  obtain ⟨tree,r,represented,copied,heapResult,nextResult,rootResult⟩ :=
    AssemblyLisp.car_first_heap_collect_result profile
  have treeSame : tree=v := represents_unique represented value
  subst tree
  obtain ⟨out,bios,post⟩ := eval_application_gc_bios copied pre valid value cs ss es bx forward originalLower
    stack stackUpper capacity fields floor
  have count : outputNext-input.data.next=r.next-current.data.next := by rw [nextResult]; omega
  rw [←heapResult,←nextResult,←rootResult] at post
  rw [←count] at bios
  exact ⟨out,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_gc_padding_runtime
#print axioms SectorLisp.X86.eval_application_gc_bios
#print axioms SectorLisp.X86.eval_application_gc_car_first_bios
