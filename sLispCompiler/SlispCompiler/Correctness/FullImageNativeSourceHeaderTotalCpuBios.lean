import SlispCompiler.Correctness.FullImageNativeSourceHeaderFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
def nativeSourceHeaderSecondStart (head : Ptr) (site : Nat) (st : State) : State := setIp (nativeSourceHeader5 head st) (BitVec.ofNat 16 (site+18))
def nativeSourceHeaderSecondZero (head tail : Ptr) (site : Nat) (st : State) : Bool := (nativeSourceCdr2 tail (nativeSourceHeaderSecondStart head site st)).flags.zero
def nativeSourceHeaderCount (head tail : Ptr) (site : Nat) (st : State) : Nat :=
  if (nativeSourceHeader4 head st).flags.zero then if nativeSourceHeaderSecondZero head tail site st then 12 else 10 else 6
def nativeSourceHeaderFinal (head tail : Ptr) (node site reject : Nat) (st : State) : State :=
  if (nativeSourceHeader4 head st).flags.zero then
    let started := nativeSourceHeaderSecondStart head site st
    let compared := nativeSourceCdr4 tail site reject started
    if nativeSourceHeaderSecondZero head tail site st then nativeSourceMovePop node compared else compared
  else setIp (nativeSourceHeader5 head st) (BitVec.ofNat 16 reject)
/-- Complete compiler37-byte source header CPU routes: first reject6, second
reject10, success12 with real SI restore. All input AX/current memory and both
actual guard outcomes are allowed. No successful history or flags premise. -/
theorem fullCompile_native_source_header_total_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (upper : (st.regs .sp-2).toNat+1<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject,image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps (nativeSourceHeaderCount head tail site st) st (nativeSourceHeaderFinal head tail node site reject st) ∧
      SectorLisp.X86.BiosExecution (nativeSourceHeaderCount head tail site st) st (nativeSourceHeaderFinal head tail node site reject st) world world [] ∧
      CodeBytesLoaded image (nativeSourceHeaderFinal head tail node site reject st) ∧
      (nativeSourceHeaderFinal head tail node site reject st).ip=BitVec.ofNat 16
        (if (nativeSourceHeader4 head st).flags.zero && nativeSourceHeaderSecondZero head tail site st then site+37 else reject) ∧
      ((nativeSourceHeader4 head st).flags.zero=true → nativeSourceHeaderSecondZero head tail site st=true →
        (nativeSourceHeaderFinal head tail node site reject st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
        (nativeSourceHeaderFinal head tail node site reject st).regs .sp=st.regs .sp ∧
        (nativeSourceHeaderFinal head tail node site reject st).regs .si=st.regs .si) := by
  obtain ⟨head,tail,reject,cell,rejectFound,firstCpu,firstCode,sp,saved⟩ :=
    fullCompile_native_source_header6_cpu compiled nodeBound code cs ss upper found entry
  have firstFrame := nativeSourceHeader5_memory_segments head st
  cases firstZero : (nativeSourceHeader4 head st).flags.zero
  · have cpu : RuntimeCore.Steps (nativeSourceHeaderCount head tail site st) st (nativeSourceHeaderFinal head tail node site reject st) := by
      simpa [nativeSourceHeaderCount,nativeSourceHeaderFinal,firstZero] using firstCpu
    exact ⟨head,tail,reject,cell,rejectFound,cpu,bios_execution_base_steps cpu world,
      by simpa [nativeSourceHeaderFinal,firstZero] using firstCode,by simp [nativeSourceHeaderFinal,firstZero,setIp],by simp [firstZero]⟩
  · have startedCpu : RuntimeCore.Steps 6 st (nativeSourceHeaderSecondStart head site st) := by
      simpa [nativeSourceHeaderSecondStart,firstZero] using firstCpu
    have startedCode : CodeBytesLoaded image (nativeSourceHeaderSecondStart head site st) := by
      simpa [nativeSourceHeaderSecondStart,firstZero] using firstCode
    have startedCs : (nativeSourceHeaderSecondStart head site st).segments .cs=BitVec.ofNat 16 image.executionSegment :=
      (congrFun firstFrame.2.1 .cs).trans cs
    obtain ⟨otherHead,otherTail,otherReject,otherCell,otherFound,secondCpu,secondCode⟩ :=
      fullCompile_native_source_cdr_guard4_cpu compiled nodeBound startedCode startedCs found rfl
    have pairEq : (head,tail)=(otherHead,otherTail) := Option.some.inj (cell.symm.trans otherCell)
    have heads := congrArg Prod.fst pairEq
    have tails := congrArg Prod.snd pairEq
    dsimp at heads tails
    subst otherHead;subst otherTail
    have rejectEq : otherReject=reject := by rw [rejectFound] at otherFound;exact (Except.ok.inj otherFound).symm
    subst otherReject
    let compared := nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site st)
    have secondFrame := nativeSourceCdr4_frame tail site reject (nativeSourceHeaderSecondStart head site st)
    have total10 : RuntimeCore.Steps 10 st compared := fullImageConsCpu_steps_trans startedCpu secondCpu
    cases secondZero : nativeSourceHeaderSecondZero head tail site st
    · have zero : (nativeSourceCdr2 tail (nativeSourceHeaderSecondStart head site st)).flags.zero=false := secondZero
      have rejectedIP : compared.ip=BitVec.ofNat 16 reject := by simp [compared,nativeSourceCdr4,zero,setIp]
      have cpu : RuntimeCore.Steps (nativeSourceHeaderCount head tail site st) st (nativeSourceHeaderFinal head tail node site reject st) := by
        simpa [nativeSourceHeaderCount,nativeSourceHeaderFinal,firstZero,secondZero,compared] using total10
      exact ⟨head,tail,reject,cell,rejectFound,cpu,bios_execution_base_steps cpu world,
        by simpa [nativeSourceHeaderFinal,firstZero,secondZero,compared] using secondCode,
        by simpa [nativeSourceHeaderFinal,firstZero,secondZero,compared] using rejectedIP,
        by simp [secondZero]⟩
    · have zero : (nativeSourceCdr2 tail (nativeSourceHeaderSecondStart head site st)).flags.zero=true := secondZero
      have comparedIP : compared.ip=BitVec.ofNat 16 (site+33) := by
        simp [compared,nativeSourceCdr4,zero,setIp]
      have comparedCs : compared.segments .cs=BitVec.ofNat 16 image.executionSegment :=
        (congrFun secondFrame.2.1 .cs).trans startedCs
      obtain ⟨tailCpu,tailCode,tailIP,ax,tailSp,tailSi⟩ := fullCompile_native_source_move_pop_cpu compiled nodeBound secondCode comparedCs found comparedIP
      have total12 := fullImageConsCpu_steps_trans total10 tailCpu
      have cpu : RuntimeCore.Steps (nativeSourceHeaderCount head tail site st) st (nativeSourceHeaderFinal head tail node site reject st) := by
        simpa [nativeSourceHeaderCount,nativeSourceHeaderFinal,firstZero,secondZero,compared] using total12
      have comparedSp : compared.regs .sp=st.regs .sp-2 := (secondFrame.2.2.2 .sp (by decide)).trans sp
      have comparedSaved : loadWord compared .ss (compared.regs .sp)=st.regs .si := by
        change read16 compared.memory (physical (compared.segments .ss) (compared.regs .sp))=st.regs .si
        rw [secondFrame.1,congrFun secondFrame.2.1 .ss,secondFrame.2.2.2 .sp (by decide)]
        exact saved
      have restoredSp : (nativeSourceMovePop node compared).regs .sp=st.regs .sp := by
        rw [tailSp,comparedSp];exact BitVec.sub_add_cancel _ _
      have restoredSi : (nativeSourceMovePop node compared).regs .si=st.regs .si := tailSi.trans comparedSaved
      exact ⟨head,tail,reject,cell,rejectFound,cpu,bios_execution_base_steps cpu world,
        by simpa [nativeSourceHeaderFinal,firstZero,secondZero,compared] using tailCode,
        by simpa [nativeSourceHeaderFinal,firstZero,secondZero,compared] using tailIP,
        by intro _ _;simpa [nativeSourceHeaderFinal,firstZero,secondZero,compared] using And.intro ax (And.intro restoredSp restoredSi)⟩
end SlispCompiler.Correctness
