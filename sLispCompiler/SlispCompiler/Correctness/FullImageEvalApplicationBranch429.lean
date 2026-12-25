import SlispCompiler.Correctness.FullImageEvalCellRuntime415
import SectorLisp.X86.EvalApplicationDispatch

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem buildRuntime_evalApplicationBranch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 422 ≤ index) (upper : index < 429) :
    runtime[index]? = (Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evalApplicationBranch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 422 ≤ index) (upper : index < 429) :
    runtime[index]? = some (binaryByte index) := by
  rw [buildRuntime_evalApplicationBranch_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte, selected]

theorem fullCompile_evalApplicationBranch_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 422 7 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 422 ≤ 422+i ∧ 422+i < 429 := by omega
  have selected := buildRuntime_evalApplicationBranch_value built
    indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[422+i]? =
      some (binaryByte (422+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (422+i),422+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (422+i,BitVec.ofNat 8 (binaryByte (422+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(binaryByte (422+i),422+i),zipped,rfl⟩
  exact loaded (422+i) (BitVec.ofNat 8 (binaryByte (422+i))) member

private theorem RuntimeOriginalWindowLoaded.application_memory_frame
    {image : Image} {before after : State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image before start count)
    (memory : after.memory = before.memory) :
    RuntimeOriginalWindowLoaded image after start count := by
  intro i inside
  rw [memory]
  exact loaded i inside

private theorem evalApplication_quoteBranch_frame (st : State)
    (_actual : ArchitectureCore.Step st (evalCond1 st)) :
    EvalReadOnly st (evalCond1 st) := by
  have setIpFrame (before : State) (nextIp : Word) :
      EvalReadOnly before (setIp before nextIp) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute]
  split <;> exact setIpFrame st _

theorem runtimeOriginalWindow_evalApplicationBranch_step {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 422 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (site : EvalCellSite)
    (branch : site = .quoteBranch ∨ site = .condCompare ∨ site = .condBranch)
    (entry : machine.ip = BitVec.ofNat 16 (evalCellSiteOffset site)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (evalCellSiteInstruction site)
        (evalCellSiteLength site) machine) := by
  have siteWindow : RuntimeOriginalWindowLoaded image machine
      (evalCellSiteOffset site) (evalCellSiteLength site) := by
    rcases branch with rfl | rfl | rfl
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 0) (kept := 2) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 2) (kept := 3) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 5) (kept := 2) (by omega)
  have consumed := fetch_runtimeOriginalWindow_prefix siteWindow cs entry
    (by cases site <;> simp [evalCellSiteLength])
    (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := eval_cell_site_certificate site
    ((fetch machine).drop (evalCellSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  refine ⟨false,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded]

private theorem fullImage_application_branch_ips {st : State}
    (entry : st.ip = 422) (notQuote : st.flags.zero = false)
    (notCond : st.regs .ax ≠ BitVec.ofNat 16 18) :
    (evalCond1 st).ip = 424 ∧ (evalCond2 st).ip = 427 ∧
    (evalCond3 st).ip = 429 := by
  have firstIp : (evalCond1 st).ip = 424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have secondIp : (evalCond2 st).ip = 427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  have zero : (evalCond2 st).flags.zero = false := by
    change (((evalCond1 st).regs .ax-BitVec.ofNat 16 18) == 0) = false
    have ax : (evalCond1 st).regs .ax = st.regs .ax := by
      unfold evalCond1
      simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,
        FullCore.execute,SectorLisp.X86.execute]
      split <;> rfl
    rw [ax]
    exact eval_subtract_beq_zero_false notCond
  refine ⟨firstIp,secondIp,?_⟩
  unfold evalCond3
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero,setIp]
  rw [secondIp]
  simp [setIp]

structure FullImageEvalApplicationEntryPost (image : Image)
    (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeOriginalWindowLoaded image out 422 7
  entry : out.ip = BitVec.ofNat 16 429
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  argumentWord : out.regs .di = encodePtr arguments
  argumentBound : PtrInHeap semantic.data.next arguments
  frame : EvalCellFrame before out

theorem fullCompile_evalApplicationBranch_execution {text : String}
    {image : Image} {semantic : AssemblyLisp.EvalState}
    {headerStart before : State} {function arguments : Ptr}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (header : FullImageEvalCellHeaderPost image semantic headerStart before
      function arguments)
    (notQuote : function ≠ .atom 12)
    (notCond : function ≠ .atom 18) :
    ArchitectureCore.Steps 3 before (evalCond3 before) ∧
    FullImageEvalApplicationEntryPost image semantic before (evalCond3 before)
      function arguments := by
  have window := fullCompile_evalApplicationBranch_originalWindow compiled runtime
  have notQuoteWord : encodePtr function ≠ BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective header.representation.heap.capacity
      header.functionBound
      (show PtrInHeap semantic.data.next (.atom 12) from by
        change 12 < 32768
        decide)
    simpa only [encodePtr] using equal
  have notCondWord : encodePtr function ≠ BitVec.ofNat 16 18 := by
    intro equal
    apply notCond
    apply encodePtr_injective header.representation.heap.capacity
      header.functionBound
      (show PtrInHeap semantic.data.next (.atom 18) from by
        change 18 < 32768
        decide)
    simpa only [encodePtr] using equal
  have quoteFlag : before.flags.zero = false := by
    rw [header.quoteFlag]
    exact eval_subtract_beq_zero_false notQuoteWord
  have condWord : before.regs .ax ≠ BitVec.ofNat 16 18 := by
    rw [header.functionWord]
    exact notCondWord
  have ips := fullImage_application_branch_ips header.entry quoteFlag condWord
  have frame := eval_cond_tail_frame before
  have first := runtimeOriginalWindow_evalApplicationBranch_step window cs
    .quoteBranch (Or.inl rfl) header.entry
  have firstFrame := evalApplication_quoteBranch_frame before first
  have window1 : RuntimeOriginalWindowLoaded image (evalCond1 before) 422 7 :=
    window.application_memory_frame firstFrame.memory
  have cs1 : (evalCond1 before).segments .cs =
      BitVec.ofNat 16 image.executionSegment :=
    (congrFun firstFrame.segments .cs).trans cs
  have second := runtimeOriginalWindow_evalApplicationBranch_step window1 cs1
    .condCompare (Or.inr (Or.inl rfl)) ips.1
  have compareFrame : EvalReadOnly (evalCond1 before) (evalCond2 before) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have window2 : RuntimeOriginalWindowLoaded image (evalCond2 before) 422 7 :=
    window1.application_memory_frame compareFrame.memory
  have cs2 : (evalCond2 before).segments .cs =
      BitVec.ofNat 16 image.executionSegment :=
    (congrFun compareFrame.segments .cs).trans cs1
  have third := runtimeOriginalWindow_evalApplicationBranch_step window2 cs2
    .condBranch (Or.inr (Or.inr rfl)) ips.2.1
  have trace : ArchitectureCore.Steps 3 before (evalCond3 before) :=
    .succ first (.succ second (.succ third (.zero _)))
  have postFrame : EvalCellFrame before (evalCond3 before) :=
    ⟨frame.memory,frame.segments,
      fun reg _ _ _ => congrFun frame.registers reg,
      frame.direction,frame.interrupt,frame.trap⟩
  exact ⟨trace,
    ⟨eval_readonly_memory header.representation frame,
      window.application_memory_frame frame.memory,ips.2.2,
      (congrFun frame.registers .ax).trans header.functionWord,
      header.functionBound,
      (congrFun frame.registers .di).trans header.argumentWord,
      header.argumentBound,postFrame⟩⟩

private theorem architectureSteps_append {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

theorem fullCompile_evalApplicationEntry429_compose {text : String}
    {image : Image} {semantic : AssemblyLisp.EvalState}
    {start headerStart before : State} {function arguments : Ptr}
    (compiled : Full.compile text = .ok image)
    (prefixSteps : ArchitectureCore.Steps 19 start before)
    (runtime : RuntimePatchesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (header : FullImageEvalCellHeaderPost image semantic headerStart before
      function arguments)
    (notQuote : function ≠ .atom 12)
    (notCond : function ≠ .atom 18) :
    ArchitectureCore.Steps 22 start (evalCond3 before) ∧
    FullImageEvalApplicationEntryPost image semantic before (evalCond3 before)
      function arguments := by
  have branch := fullCompile_evalApplicationBranch_execution compiled runtime cs
    header notQuote notCond
  exact ⟨by simpa using architectureSteps_append prefixSteps branch.1,branch.2⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_evalApplicationBranch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_evalApplicationBranch_value
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationBranch_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalApplicationBranch_step
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationBranch_execution
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationEntry429_compose
