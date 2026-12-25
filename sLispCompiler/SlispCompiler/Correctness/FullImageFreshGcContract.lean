import SlispCompiler.Correctness.FullImageGcTargetBodies

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-- The fresh-cell information which the common evaluator entry contract does
not carry: the staged source/scratch heap, the collector mark word, and the
particular source cell named by DI. -/
structure FullImageFreshGcPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve mark base next a : Nat) (environment candidate p q : Ptr) :
    Prop extends FullImageGcDiPre image semantic machine limit reserve
      environment candidate where
  staged : StagedHeap machine semantic.eval.data.heap mark base next
  markWord : machine.regs .dx = encodeCell mark
  candidateCell : candidate = .cell a
  source : semantic.eval.data.heap a = some (p,q)
  inSource : a < base
  newCell : mark ≤ a

theorem FullImageFreshGcPre.environment_eq_mark {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat} {environment candidate p q : Ptr}
    (pre : FullImageFreshGcPre image semantic machine limit reserve mark base
      next a environment candidate p q) :
    encodePtr environment = encodeCell mark :=
  pre.toFullImageGcDiPre.environment_eq_mark_of_markWord pre.markWord

/-- Unlike `StackWordLayout`, this is the exact layout needed to frame heap
words: it deliberately says nothing about CS. -/
structure FullImageDataStackWordLayout (st : State) (offset : Word) : Prop where
  ds : st.segments .ds = 0x7c0
  ss : st.segments .ss = 0x7c0
  lower : 512 ≤ offset.toNat
  upper : offset.toNat + 1 < 32768

theorem fullImageDataStack_word_bounds {st : State} {offset : Word}
    (layout : FullImageDataStackWordLayout st offset) :
    offset.toNat + 1 < 65536 ∧
    (physical (st.segments .ss) offset).toNat + 1 < 1048576 := by
  refine ⟨by have := layout.upper; omega,?_⟩
  rw [layout.ss,physical_boot_toNat]
  omega

theorem fullImageDataStack_heap_apart {st : State} {offset : Word}
    (layout : FullImageDataStackWordLayout st offset)
    {a : Nat} (bound : a < 8192) (d : Nat) (field : d ≤ 2) :
    WordApart (physical (st.segments .ds)
      (encodeCell a + BitVec.ofNat 16 d))
      (physical (st.segments .ss) offset) := by
  have heap : (physical (st.segments .ds)
      (encodeCell a + BitVec.ofNat 16 d)).toNat = 64512 + 4*a+d := by
    rw [layout.ds,cellField_toNat bound d field]
  have stack : (physical (st.segments .ss) offset).toNat =
      31744+offset.toNat := by
    rw [layout.ss,physical_boot_toNat]
  apply wordApart_symm
  apply wordApart_of_lt (fullImageDataStack_word_bounds layout).2
  · rw [heap]; omega
  · have stackUpper :
        (physical (st.segments .ss) offset).toNat + 1 < 64512 := by
      rw [stack]
      have := layout.upper
      omega
    have heapLower : 64512 ≤ (physical (st.segments .ds)
        (encodeCell a + BitVec.ofNat 16 d)).toNat := by
      rw [heap]
      omega
    exact Nat.lt_of_lt_of_le stackUpper heapLower

theorem fullImageDataStack_store_heap_field {st : State} {offset : Word}
    (layout : FullImageDataStackWordLayout st offset)
    {a : Nat} (bound : a < 8192) (d : Nat) (field : d ≤ 2)
    (value : Word) :
    loadWord (storeWord st .ss offset value) .ds
      (encodeCell a + BitVec.ofNat 16 d) =
      loadWord st .ds (encodeCell a + BitVec.ofNat 16 d) := by
  have apart := fullImageDataStack_heap_apart layout bound d field
  exact read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2

theorem fullImageDataStack_stagedHeap_store {st : State} {h : Heap}
    {mark base next : Nat} (heap : StagedHeap st h mark base next)
    {offset : Word} (layout : FullImageDataStackWordLayout st offset)
    (value : Word) : StagedHeap (storeWord st .ss offset value)
      h mark base next := by
  refine ⟨heap.order,heap.lower,heap.ds,heap.capacity,heap.frontier,
    heap.domain,heap.children,heap.sourceChildren,heap.scratchChildren,?_⟩
  intro cell car cdr hc
  have bound : cell < 8192 := by
    have := heap.domain cell car cdr hc
    have := heap.capacity
    omega
  have carFrame : loadWord (storeWord st .ss offset value) .ds
      (encodeCell cell) = loadWord st .ds (encodeCell cell) := by
    simpa using fullImageDataStack_store_heap_field layout bound 0
      (by decide) value
  have cdrFrame : loadWord (storeWord st .ss offset value) .ds
      (encodeCell cell+2) = loadWord st .ds (encodeCell cell+2) := by
    simpa using fullImageDataStack_store_heap_field layout bound 2
      (by decide) value
  simpa only [MachineCell,carFrame,cdrFrame] using heap.encoded cell car cdr hc

theorem buildRuntime_gcFresh_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 308 ≤ index) (upper : index < 315) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_gcFresh_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 308 7 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_gcFresh_value built
    (index := 308+i) (by omega) (by omega)
  have listSelected : runtime.toList[308+i]? =
      some (binaryByte (308+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (308+i),308+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (308+i) (BitVec.ofNat 8 (binaryByte (308+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

def gcFresh308Instruction : RuntimeCore.Instruction :=
  .base (.base (.core (.push
    (.memory ⟨some .bx,some .di,0,.ds⟩))))

def gcFresh308After (machine : State) : State :=
  RuntimeCore.execute false gcFresh308Instruction 2 machine

theorem runtimeOriginalWindow_gcFresh_step_308 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 308 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    ArchitectureCore.Step machine (gcFresh308After machine) := by
  have fetched := fetch_runtimeOriginalWindow_prefix loaded cs ip
    (by decide) (by rw [Binary.size]; decide)
  have complete : (fetch machine).take 6 = fetch machine := by
    apply List.take_of_length_le
    simp [fetch]
  rw [complete] at fetched
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.memory ⟨some .bx,some .di,0,.ds⟩),2) := by
    rw [fetched]
    exact gc_window_push_cdr
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base gcFresh308Instruction,2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode gcFresh308Instruction
    rw [core]
  exact ⟨.base gcFresh308Instruction,2,decoded,
    .base false gcFresh308Instruction 2 machine⟩

/-- The first raw308 instruction is an actual full-image step, and its real
stack write preserves the staged heap without any legacy CS=0x07c0 premise. -/
theorem FullImageFreshGcPre.step_308 {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat} {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve mark base
      next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    ArchitectureCore.Step machine (gcFresh308After machine) ∧
    StagedHeap (gcFresh308After machine) semantic.eval.data.heap
      mark base next := by
  have step := runtimeOriginalWindow_gcFresh_step_308
    ((fullCompile_gcFresh_originalWindow compiled
      pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.runtimeWrites).subwindow
        (skip := 0) (kept := 6) (by omega))
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment ip
  have lower := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
  have upper := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room.upper
  have spNat := word_decrement_toNat (machine.regs .sp) 2 (by omega)
  have stackSegment :=
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.stackSegment
  rw [(fullCompile_loaderCertificate compiled).addresses.dataSegment] at stackSegment
  have layout : FullImageDataStackWordLayout machine (machine.regs .sp-2) := by
    refine ⟨pre.staged.ds,stackSegment,?_,?_⟩
    · change 512 ≤ (machine.regs .sp-BitVec.ofNat 16 2).toNat
      rw [spNat]
      omega
    · change (machine.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
      rw [spNat]
      omega
  let before := setReg (setIp machine (machine.ip+2)) .sp
    (machine.regs .sp-2)
  have stagedBefore : StagedHeap before semantic.eval.data.heap mark base next :=
    stagedHeap_frame pre.staged rfl rfl (by simp [before,setReg,setIp])
  have layoutBefore : FullImageDataStackWordLayout before
      (machine.regs .sp-2) := ⟨layout.ds,layout.ss,layout.lower,layout.upper⟩
  have stored := fullImageDataStack_stagedHeap_store stagedBefore layoutBefore
    (readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
  refine ⟨step,?_⟩
  simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,before] using stored

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.environment_eq_mark
#print axioms SlispCompiler.Correctness.fullImageDataStack_stagedHeap_store
#print axioms SlispCompiler.Correctness.fullCompile_gcFresh_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcFresh_step_308
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.step_308
