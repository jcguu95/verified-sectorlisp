import SlispCompiler.Correctness.FullImageFreshGcRepresentedExecution
import SectorLisp.X86.GcCallPrelude

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

private theorem buildRuntime_gcCall_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 448 ≤ index) (upper : index < 471) :
    runtime[index]?=some (binaryByte index) := by
  have framed : runtime[index]?=(Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;> simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take,
    show index<471 from upper,↓reduceIte]
  have binaryBound : index<Binary.bytes.length := by rw [Binary.size]; omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

/-- Every original window in raw448 through raw470 has compiler provenance. -/
theorem fullCompile_gcCall_originalWindow {text : String} {image : Image}
    {st : State} {offset : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 448 ≤ offset) (upper : offset+6 ≤ 471) :
    RuntimeOriginalWindowLoaded image st offset 6 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_gcCall_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

private theorem gcCall_loaded_step {image : Image} {st : State}
    {offset length : Nat} {instruction : Instruction}
    (loaded : RuntimeOriginalWindowLoaded image st offset 6)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ip : st.ip=BitVec.ofNat 16 offset) (bound : offset+6 ≤ 471)
    (decoded : decode ((List.range 6).map (fun i => binaryByte (offset+i)))=
      some (instruction,length)) :
    ArchitectureCore.Step st (execute instruction length st) := by
  have fetched := fetch_runtimeOriginalWindow_prefix loaded cs ip
    (by decide) (by rw [Binary.size]; omega)
  have complete : (fetch st).take 6=fetch st := by
    apply List.take_of_length_le; simp [fetch]
  rw [complete] at fetched
  have core : decode (fetch st)=some (instruction,length) := by rw [fetched]; exact decoded
  have fullDecoded : ArchitectureCore.decode (fetch st)=
      some (.base (.base (.base (.core instruction))),length) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode FullCore.decode
    rw [core]
  exact ⟨.base (.base (.base (.core instruction))),length,fullDecoded,
    .base false (.base (.base (.core instruction))) length st⟩

/-- The original raw448 POP/MOV/XCHG/CALL executes under the actual compiled CS. -/
theorem fullCompile_gcCall_steps {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=448) : ArchitectureCore.Steps 4 st (gcCall4 st) := by
  have ip1 : (gcCall1 st).ip=449 := by change st.ip+1=449; rw [entry]; rfl
  have ip2 : (gcCall2 st).ip=451 := by change (gcCall1 st).ip+2=451; rw [ip1]; rfl
  have ip3 : (gcCall3 st).ip=452 := by change (gcCall2 st).ip+1=452; rw [ip2]; rfl
  have code1 : RuntimePatchesLoaded image (gcCall1 st) := loaded
  have code2 : RuntimePatchesLoaded image (gcCall2 st) := loaded
  have code3 : RuntimePatchesLoaded image (gcCall3 st) := loaded
  exact .succ (gcCall_loaded_step (fullCompile_gcCall_originalWindow compiled loaded
      (by decide) (by decide)) cs entry (by decide) (by decide))
    (.succ (gcCall_loaded_step (fullCompile_gcCall_originalWindow compiled code1
      (by decide) (by decide)) cs ip1 (by decide) (by decide))
      (.succ (gcCall_loaded_step (fullCompile_gcCall_originalWindow compiled code2
        (by decide) (by decide)) cs ip2 (by decide) (by decide))
        (.succ (gcCall_loaded_step (fullCompile_gcCall_originalWindow compiled code3
          (by decide) (by decide)) cs ip3 (by decide) (by decide)) (.zero _))))

private theorem gcCall_ip {st : State} (entry : st.ip=448) :
    (gcCall4 st).ip=304 := by
  have ip1 : (gcCall1 st).ip=449 := by change st.ip+1=449; rw [entry]; rfl
  have ip2 : (gcCall2 st).ip=451 := by change (gcCall1 st).ip+2=451; rw [ip1]; rfl
  have ip3 : (gcCall3 st).ip=452 := by change (gcCall2 st).ip+1=452; rw [ip2]; rfl
  change (gcCall3 st).ip+3+BitVec.ofNat 16 0xff69=304
  rw [ip3]; rfl

attribute [local irreducible] gcCall4

private theorem gcCall_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle)
    (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction n generalizing st with
  | zero => cases first; simpa only [Nat.zero_add] using second
  | succ n ih =>
    cases first with
    | succ instruction tail =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 m] using
        ArchitectureCore.Steps.succ instruction (ih tail)

/-- The actual root CALL constructs the recursive raw304 entry and retains
all loaded byte views. Source and finite resources are owned at raw448. -/
theorem fullCompile_gcCall_recursiveEntry {text : String} {image : Image}
    {st : State} {h : Heap} {mark base : Nat} {root : Ptr}
    (compiled : Full.compile text=.ok image)
    (heap : StagedHeap st h mark base base)
    (runtime : RuntimePatchesLoaded image st) (code : CodeBytesLoaded image st)
    (data : DataBytesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=448)
    (rootWord : st.regs .ax=encodePtr root) (rootBound : PtrInHeap base root)
    (savedMark : loadWord st .ss (st.regs .sp)=encodeCell mark)
    (lower : 4096 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) :
    ArchitectureCore.Steps 4 st (gcCall4 st) ∧
      FullImageGcRecursiveEntry image (gcCall4 st) h mark base base root 455 := by
  have layout : FullImageDataStackWordLayout st (st.regs .sp) :=
    ⟨heap.ds,ss,by omega,upper⟩
  have stageStore := fullImageDataStack_stagedHeap_store heap layout (455 : Word)
  have memory := gc_call_memory st entry
  have stage : StagedHeap (gcCall4 st) h mark base base := by
    apply stagedHeap_frame stageStore
    · exact congrFun (gc_call_segments st) .ds
    · exact memory
    · simp only [gc_call_regs]; rfl
  have runtimeOut : RuntimePatchesLoaded image (gcCall4 st) := by
    intro offset byte member
    rw [memory]
    exact (runtime.fullImage_stack_store compiled ss upper
      (value := (455 : Word))) offset byte member
  have codeOut : CodeBytesLoaded image (gcCall4 st) := by
    intro offset byte member
    rw [memory]
    exact (code.fullImage_stack_store compiled ss upper
      (value := (455 : Word))) offset byte member
  have dataOut : DataBytesLoaded image (gcCall4 st) := by
    intro offset byte member
    rw [memory]
    exact (data.fullImage_stack_store compiled layout lower
      (value := (455 : Word))) offset byte member
  refine ⟨fullCompile_gcCall_steps compiled runtime cs entry,
    stage,runtimeOut,codeOut,dataOut,?_,?_,rootBound,?_,?_,?_,?_,?_,?_,?_⟩
  · exact gcCall_ip entry
  · simp only [gc_call_regs]; exact rootWord
  · simp only [gc_call_regs]; exact savedMark
  · rw [gc_call_segments]; exact cs
  · rw [gc_call_segments]; exact heap.ds
  · rw [gc_call_segments]; exact ss
  · simp only [gc_call_regs]; omega
  · simp only [gc_call_regs]; exact upper
  · exact gc_call_return_word entry

/-- The raw448 saved mark bounds the static initial heap. Its actual CALL
constructs raw304 entry and the represented recursive execution, with no copy
run or successful machine history supplied by the caller. -/
theorem fullCompile_gcCall_represented_execution
    {text : String} {image : Image} {src h : Heap} {st : State}
    {mark base : Nat} {root : Ptr} {value : Value}
    (compiled : Full.compile text=.ok image)
    (heap : StagedHeap st h mark base base)
    (runtime : RuntimePatchesLoaded image st) (code : CodeBytesLoaded image st)
    (data : DataBytesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=448)
    (rootWord : st.regs .ax=encodePtr root) (rootBound : PtrInHeap base root)
    (savedMark : loadWord st .ss (st.regs .sp)=encodeCell mark)
    (sourceChildren : ∀ cell p q, src cell=some (p,q) →
      PtrInHeap base p ∧ PtrInHeap base q)
    (closed : OldClosed src mark) (represented : Represents src root value)
    (agree : OldAgree src h base) (bx : st.regs .bx=2)
    (direction : st.flags.direction=false)
    (stackBudget : FullImageGcRecursiveStackBudget (value.depth+1) st)
    (upper : (st.regs .sp).toNat+1<32768)
    (heapBudget : base+value.cells+1<8192)
    (initialBound : image.initialHeap.size ≤ mark) :
    ∃ r out steps,
      copy src mark (value.depth+1) h base root=some r ∧
      ArchitectureCore.Steps (4+steps) st out ∧
      FullImageGcRecursiveOwnedPost image (gcCall4 st) out r.heap mark base
        base r.next steps r.root ∧
      Represents r.heap r.root value ∧ out.ip=455 := by
  have lower : 4096 ≤ (st.regs .sp).toNat := by
    unfold FullImageGcRecursiveStackBudget at stackBudget; omega
  have actual := fullCompile_gcCall_recursiveEntry compiled heap runtime code data
    cs ss entry rootWord rootBound savedMark lower upper
  have childBx : (gcCall4 st).regs .bx=2 := by simp only [gc_call_regs]; exact bx
  have si : (gcCall4 st).regs .si=encodeCell base := by
    rw [gc_call_regs]; exact heap.frontier
  have childDirection : (gcCall4 st).flags.direction=false :=
    (gc_call_direction st).trans direction
  have childBudget : FullImageGcRecursiveStackBudget (value.depth+1) (gcCall4 st) := by
    unfold FullImageGcRecursiveStackBudget at stackBudget ⊢
    simpa only [gc_call_regs] using stackBudget
  have staticBound : image.initialHeap.size ≤ base := by
    have := heap.order; omega
  obtain ⟨r,out,steps,run,post,valuePost⟩ := fullImageGc_represented_execution
    compiled sourceChildren closed represented agree actual.2 childBx si
    childDirection childBudget heapBudget staticBound
  exact ⟨r,out,steps,run,gcCall_append actual.1 post.post.trace,
    post,valuePost,post.post.returned.trans actual.2.returnAddress⟩

#print axioms SlispCompiler.Correctness.fullCompile_gcCall_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_gcCall_steps
#print axioms SlispCompiler.Correctness.fullCompile_gcCall_recursiveEntry
#print axioms SlispCompiler.Correctness.fullCompile_gcCall_represented_execution
end SlispCompiler.Correctness
