import SlispCompiler.Correctness.FullImageEvalApplicationBranch429
import SlispCompiler.Correctness.FullImageFreshGcPrefix
import SectorLisp.X86.EvalApplicationFrames

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 4000000

/-- The application prelude is immediately after all runtime patch sites. -/
theorem buildRuntime_evalApplicationPrelude_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 429 ≤ index) (upper : index < 435) :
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

theorem fullCompile_evalApplicationPrelude_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 429 6 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_evalApplicationPrelude_value built
    (index := 429+i) (by omega) (by omega)
  have listSelected : runtime.toList[429+i]? =
      some (binaryByte (429+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (429+i),429+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (429+i) (BitVec.ofNat 8 (binaryByte (429+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem runtimeOriginalWindow_evalApplication_step_429 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 429 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 429) :
    ArchitectureCore.Step machine (evalApplicationPrep1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 0) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (429+i)) = [0x52] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.reg .dx),1) := by
    have decoded : SectorLisp.X86.decode
        ([0x52] ++ (fetch machine).drop 1) =
          some (.push (.reg .dx),1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.push (.reg .dx))))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_evalApplication_step_430 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 429 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 430) :
    ArchitectureCore.Step machine (execute (.push (.reg .cx)) 1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 1) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (430+i)) = [0x51] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.reg .cx),1) := by
    have decoded : SectorLisp.X86.decode
        ([0x51] ++ (fetch machine).drop 1) =
          some (.push (.reg .cx),1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.push (.reg .cx))))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_evalApplication_step_431 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 429 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 431) :
    ArchitectureCore.Step machine (execute (.push (.reg .ax)) 1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 2) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (431+i)) = [0x50] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.reg .ax),1) := by
    have decoded : SectorLisp.X86.decode
        ([0x50] ++ (fetch machine).drop 1) =
          some (.push (.reg .ax),1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.push (.reg .ax))))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_evalApplication_step_432 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 429 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 432) :
    ArchitectureCore.Step machine
      (execute (.callRelative (BitVec.ofNat 16 0xff2c)) 3 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 3) (kept := 3) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 3).map (fun i => binaryByte (432+i)) =
      [0xe8,0x2c,0xff] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 0xff2c),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,0x2c,0xff] ++ (fetch machine).drop 3) =
          some (.callRelative (BitVec.ofNat 16 0xff2c),3) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.callRelative (BitVec.ofNat 16 0xff2c))))),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,3,decoded,.base false _ 3 machine⟩

/-- Full-image counterpart of `EvalApplicationEvlisPre`.  All semantic,
    saved-word and control fields are identical; the invalid legacy
    `RuntimeCodeLoaded` field is replaced by the compiler's patched-runtime
    view and its actual execution segment. -/
structure FullImageEvalApplicationEvlisPre (image : Image)
    (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments environment : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  runtime : RuntimePatchesLoaded image out
  codeSegment : out.segments .cs = BitVec.ofNat 16 image.executionSegment
  stackSegment : out.segments .ss = 0x7c0
  entry : out.ip = 223
  argumentsWord : out.regs .di = encodePtr arguments
  argumentsBound : PtrInHeap semantic.data.next arguments
  functionBound : PtrInHeap semantic.data.next function
  environmentBound : PtrInHeap semantic.data.next environment
  savedFunction : loadWord out .ss (before.regs .sp-2-2-2) = encodePtr function
  savedMark : loadWord out .ss (before.regs .sp-2-2) = encodeCell semantic.data.next
  savedEnvironment : loadWord out .ss (before.regs .sp-2) = encodePtr environment
  returnWord : loadWord out .ss (out.regs .sp) = 435
  stack : out.regs .sp = before.regs .sp-2-2-2-2
  environmentWord : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

private theorem RuntimeOriginalWindowLoaded.application_control_frame
    {image : Image} {before after : State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image before start count)
    (memory : after.memory = before.memory) :
    RuntimeOriginalWindowLoaded image after start count := by
  intro i inside
  rw [memory]
  exact loaded i inside

private theorem RuntimePatchesLoaded.application_control_frame
    {image : Image} {before after : State}
    (loaded : RuntimePatchesLoaded image before)
    (memory : after.memory = before.memory) :
    RuntimePatchesLoaded image after := by
  intro i byte member
  rw [memory]
  exact loaded i byte member

private theorem fullImageDataStack_machineHeap_store
    {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) {offset : Word}
    (layout : FullImageDataStackWordLayout st offset) (value : Word) :
    MachineHeap (storeWord st .ss offset value) heap next := by
  refine ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  have bound : address < 8192 := by
    have := rep.domain address car cdr cell
    have := rep.capacity
    omega
  have first : loadWord (storeWord st .ss offset value) .ds
      (encodeCell address) = loadWord st .ds (encodeCell address) := by
    simpa using fullImageDataStack_store_heap_field layout bound 0
      (by decide) value
  have second : loadWord (storeWord st .ss offset value) .ds
      (encodeCell address+2) = loadWord st .ds (encodeCell address+2) := by
    simpa using fullImageDataStack_store_heap_field layout bound 2
      (by decide) value
  simpa only [MachineCell,first,second] using rep.encoded address car cdr cell

private theorem machineHeap_application_setIp {st : State} {heap : Heap}
    {next : Nat} (rep : MachineHeap st heap next) (ip : Word) :
    MachineHeap (setIp st ip) heap next := by
  refine ⟨by simpa [setIp] using rep.ds,rep.capacity,
    by simpa [setIp] using rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,setIp] using rep.encoded address car cdr cell

private theorem fullImageDataStack_push_heap
    {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next)
    (layout : FullImageDataStackWordLayout st (st.regs .sp-2))
    (source : Operand) (length : Nat) :
    MachineHeap (execute (.push source) length st) heap next := by
  let prepared := setReg (setIp st (st.ip+BitVec.ofNat 16 length)) .sp
    (st.regs .sp-2)
  have preparedRep : MachineHeap prepared heap next := by
    refine ⟨rep.ds,rep.capacity,?_,rep.domain,rep.children,?_⟩
    · simpa [prepared,setReg,setIp] using rep.frontier
    · intro address car cdr cell
      simpa [MachineCell,loadWord,prepared,setReg,setIp] using
        rep.encoded address car cdr cell
  have preparedLayout : FullImageDataStackWordLayout prepared
      (st.regs .sp-2) :=
    ⟨by simpa [prepared,setReg,setIp] using layout.ds,
      by simpa [prepared,setReg,setIp] using layout.ss,
      layout.lower,layout.upper⟩
  exact fullImageDataStack_machineHeap_store preparedRep preparedLayout _

private theorem fullImageDataStack_call_heap
    {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next)
    (layout : FullImageDataStackWordLayout st (st.regs .sp-2))
    (displacement : Word) (length : Nat) :
    MachineHeap (execute (.callRelative displacement) length st) heap next := by
  let nextState := setIp st (st.ip+BitVec.ofNat 16 length)
  let prepared := setReg nextState .sp (st.regs .sp-2)
  have preparedRep : MachineHeap prepared heap next := by
    refine ⟨rep.ds,rep.capacity,?_,rep.domain,rep.children,?_⟩
    · simpa [prepared,nextState,setReg,setIp] using rep.frontier
    · intro address car cdr cell
      simpa [MachineCell,loadWord,prepared,nextState,setReg,setIp] using
        rep.encoded address car cdr cell
  have preparedLayout : FullImageDataStackWordLayout prepared
      (st.regs .sp-2) :=
    ⟨by simpa [prepared,nextState,setReg,setIp] using layout.ds,
      by simpa [prepared,nextState,setReg,setIp] using layout.ss,
      layout.lower,layout.upper⟩
  have stored := fullImageDataStack_machineHeap_store preparedRep
    preparedLayout nextState.ip
  have targeted := machineHeap_application_setIp stored
    (nextState.ip+displacement)
  simpa [SectorLisp.X86.execute,nextState,prepared] using targeted

private theorem application_decrement_local (value : Word)
    (lower : 2 ≤ value.toNat) : (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

private theorem fullImage_evalApplication_representation
    {semantic : AssemblyLisp.EvalState} {before : State}
    (rep : EvalMemoryRep semantic before)
    (entry : before.ip = 429) (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768)
    (heapOut : MachineHeap (evalApplicationPrep4 before)
      semantic.data.heap semantic.data.next)
    (atomicBelow : ∀ symbol car cdr,
      semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8) :
    EvalMemoryRep semantic (evalApplicationPrep4 before) := by
  have frame := eval_application_prep_frame before
  refine ⟨heapOut,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  refine atomic_fields_frame (after := evalApplicationPrep4 before)
    rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds) ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (before.segments .ds)
        (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply eval_application_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

theorem fullCompile_evalApplicationPrelude_execution {text : String}
    {image : Image} {semantic : AssemblyLisp.EvalState}
    {headerStart before : State} {function arguments environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before)
    (application : FullImageEvalApplicationEntryPost image semantic
      headerStart before function arguments)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : before.segments .ss = 0x7c0)
    (environmentWord : before.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (lower : 520 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr,
      semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8) :
    ArchitectureCore.Steps 4 before (evalApplicationPrep4 before) ∧
      FullImageEvalApplicationEvlisPre image semantic before
        (evalApplicationPrep4 before) function arguments environment := by
  have window := fullCompile_evalApplicationPrelude_originalWindow compiled runtime
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have firstOffset := application_decrement_local (before.regs .sp) (by omega)
  have firstLayout : FullImageDataStackWordLayout before
      (before.regs .sp-2) :=
    ⟨application.representation.heap.ds,ss,
      by rw [firstOffset]; omega,by rw [firstOffset]; omega⟩
  have firstHeap := fullImageDataStack_push_heap
    application.representation.heap
    firstLayout (.reg .dx) 1
  have firstNat : ((evalApplicationPrep1 before).regs .sp).toNat =
      (before.regs .sp).toNat-2 := by
    change (before.regs .sp-2).toNat = _
    exact application_decrement_local _ (by omega)
  have secondLayout : FullImageDataStackWordLayout (evalApplicationPrep1 before)
      ((evalApplicationPrep1 before).regs .sp-2) :=
    ⟨by simpa [evalApplicationPrep1,SectorLisp.X86.execute,setReg,setIp,
        storeWord,setMemory] using application.representation.heap.ds,
      by simpa [evalApplicationPrep1,SectorLisp.X86.execute,setReg,setIp,
        storeWord,setMemory] using ss,
      by rw [application_decrement_local _ (by rw [firstNat]; omega),firstNat]; omega,
      by rw [application_decrement_local _ (by rw [firstNat]; omega),firstNat]; omega⟩
  have secondHeap := fullImageDataStack_push_heap firstHeap secondLayout
    (.reg .cx) 1
  have secondNat : ((evalApplicationPrep2 before).regs .sp).toNat =
      (before.regs .sp).toNat-4 := by
    change (((evalApplicationPrep1 before).regs .sp)-2).toNat = _
    rw [application_decrement_local _ (by rw [firstNat]; omega),firstNat]
    omega
  have thirdLayout : FullImageDataStackWordLayout (evalApplicationPrep2 before)
      ((evalApplicationPrep2 before).regs .sp-2) :=
    ⟨by simpa [evalApplicationPrep2,evalApplicationPrep1,
        SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory] using
          application.representation.heap.ds,
      by simpa [evalApplicationPrep2,evalApplicationPrep1,
        SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory] using ss,
      by rw [application_decrement_local _ (by rw [secondNat]; omega),secondNat]; omega,
      by rw [application_decrement_local _ (by rw [secondNat]; omega),secondNat]; omega⟩
  have thirdHeap := fullImageDataStack_push_heap secondHeap thirdLayout
    (.reg .ax) 1
  have thirdNat : ((evalApplicationPrep3 before).regs .sp).toNat =
      (before.regs .sp).toNat-6 := by
    change (((evalApplicationPrep2 before).regs .sp)-2).toNat = _
    rw [application_decrement_local _ (by rw [secondNat]; omega),secondNat]
    omega
  have callLayout : FullImageDataStackWordLayout (evalApplicationPrep3 before)
      ((evalApplicationPrep3 before).regs .sp-2) :=
    ⟨by simpa [evalApplicationPrep3,evalApplicationPrep2,evalApplicationPrep1,
        SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory] using
          application.representation.heap.ds,
      by simpa [evalApplicationPrep3,evalApplicationPrep2,evalApplicationPrep1,
        SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory] using ss,
      by rw [application_decrement_local _ (by rw [thirdNat]; omega),thirdNat]; omega,
      by rw [application_decrement_local _ (by rw [thirdNat]; omega),thirdNat]; omega⟩
  have finalHeap := fullImageDataStack_call_heap thirdHeap callLayout
    (BitVec.ofNat 16 65324) 3
  have first := runtimeOriginalWindow_evalApplication_step_429 window cs
    application.entry
  let firstBefore := setReg (setIp before (before.ip+1)) .sp
    (before.regs .sp-2)
  have windowFirstPrepared := window.application_control_frame
    (after := firstBefore) (by simp [firstBefore,setReg,setIp])
  have window1Store := windowFirstPrepared.fullImage_stack_store
    addresses.executionSegment (st := firstBefore)
    (offset := before.regs .sp-2)
    (value := readOperand before (.reg .dx))
    (by simpa [firstBefore,setReg,setIp] using ss)
    firstLayout.upper (by omega : 429+6 ≤ 65536)
  have window1 : RuntimeOriginalWindowLoaded image
      (evalApplicationPrep1 before) 429 6 := by
    simpa [evalApplicationPrep1,SectorLisp.X86.execute,firstBefore]
      using window1Store
  have cs1 : (evalApplicationPrep1 before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [evalApplicationPrep1,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using cs
  have ip1 : (evalApplicationPrep1 before).ip = BitVec.ofNat 16 430 := by
    simp [evalApplicationPrep1,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,application.entry]
  have second := runtimeOriginalWindow_evalApplication_step_430 window1 cs1 ip1
  let secondBefore := setReg (setIp (evalApplicationPrep1 before)
    ((evalApplicationPrep1 before).ip+1)) .sp
    ((evalApplicationPrep1 before).regs .sp-2)
  have windowSecondPrepared := window1.application_control_frame
    (after := secondBefore) (by simp [secondBefore,setReg,setIp])
  have window2Store := windowSecondPrepared.fullImage_stack_store
    addresses.executionSegment (st := secondBefore)
    (offset := (evalApplicationPrep1 before).regs .sp-2)
    (value := readOperand (evalApplicationPrep1 before) (.reg .cx))
    (by simpa [secondBefore,setReg,setIp] using secondLayout.ss)
    secondLayout.upper (by omega : 429+6 ≤ 65536)
  have window2 : RuntimeOriginalWindowLoaded image
      (evalApplicationPrep2 before) 429 6 := by
    simpa [evalApplicationPrep2,SectorLisp.X86.execute,secondBefore]
      using window2Store
  have cs2 : (evalApplicationPrep2 before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [evalApplicationPrep2,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using cs1
  have ip2 : (evalApplicationPrep2 before).ip = BitVec.ofNat 16 431 := by
    simp [evalApplicationPrep2,evalApplicationPrep1,
      SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,
      application.entry]
  have third := runtimeOriginalWindow_evalApplication_step_431 window2 cs2 ip2
  let thirdBefore := setReg (setIp (evalApplicationPrep2 before)
    ((evalApplicationPrep2 before).ip+1)) .sp
    ((evalApplicationPrep2 before).regs .sp-2)
  have windowThirdPrepared := window2.application_control_frame
    (after := thirdBefore) (by simp [thirdBefore,setReg,setIp])
  have window3Store := windowThirdPrepared.fullImage_stack_store
    addresses.executionSegment (st := thirdBefore)
    (offset := (evalApplicationPrep2 before).regs .sp-2)
    (value := readOperand (evalApplicationPrep2 before) (.reg .ax))
    (by simpa [thirdBefore,setReg,setIp] using thirdLayout.ss)
    thirdLayout.upper (by omega : 429+6 ≤ 65536)
  have window3 : RuntimeOriginalWindowLoaded image
      (evalApplicationPrep3 before) 429 6 := by
    simpa [evalApplicationPrep3,SectorLisp.X86.execute,thirdBefore]
      using window3Store
  have cs3 : (evalApplicationPrep3 before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [evalApplicationPrep3,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using cs2
  have ip3 : (evalApplicationPrep3 before).ip = BitVec.ofNat 16 432 := by
    simp [evalApplicationPrep3,evalApplicationPrep2,evalApplicationPrep1,
      SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,
      application.entry]
  have fourth := runtimeOriginalWindow_evalApplication_step_432 window3 cs3 ip3
  have trace : ArchitectureCore.Steps 4 before
      (evalApplicationPrep4 before) :=
    .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have runtimeFirstPrepared := runtime.application_control_frame
    (after := firstBefore) (by simp [firstBefore,setReg,setIp])
  have runtime1Store := runtimeFirstPrepared.fullImage_stack_store compiled
    (offset := before.regs .sp-2) (value := readOperand before (.reg .dx))
    ss firstLayout.upper
  have runtime1 : RuntimePatchesLoaded image (evalApplicationPrep1 before) := by
    simpa [evalApplicationPrep1,SectorLisp.X86.execute,firstBefore] using
      runtime1Store
  have runtimeSecondPrepared := runtime1.application_control_frame
    (after := secondBefore) (by simp [secondBefore,setReg,setIp])
  have runtime2Store := runtimeSecondPrepared.fullImage_stack_store compiled
    (offset := (evalApplicationPrep1 before).regs .sp-2)
    (value := readOperand (evalApplicationPrep1 before) (.reg .cx))
    secondLayout.ss secondLayout.upper
  have runtime2 : RuntimePatchesLoaded image (evalApplicationPrep2 before) := by
    simpa [evalApplicationPrep2,SectorLisp.X86.execute,secondBefore] using
      runtime2Store
  have runtimeThirdPrepared := runtime2.application_control_frame
    (after := thirdBefore) (by simp [thirdBefore,setReg,setIp])
  have runtime3Store := runtimeThirdPrepared.fullImage_stack_store compiled
    (offset := (evalApplicationPrep2 before).regs .sp-2)
    (value := readOperand (evalApplicationPrep2 before) (.reg .ax))
    thirdLayout.ss thirdLayout.upper
  have runtime3 : RuntimePatchesLoaded image (evalApplicationPrep3 before) := by
    simpa [evalApplicationPrep3,SectorLisp.X86.execute,thirdBefore] using
      runtime3Store
  let callNext := setIp (evalApplicationPrep3 before)
    ((evalApplicationPrep3 before).ip+3)
  let callBefore := setReg callNext .sp
    ((evalApplicationPrep3 before).regs .sp-2)
  have runtimeCallPrepared := runtime3.application_control_frame
    (after := callBefore) (by simp [callBefore,callNext,setReg,setIp])
  have runtime4 := runtimeCallPrepared.fullImage_stack_store compiled
    (offset := (evalApplicationPrep3 before).regs .sp-2)
    (value := callNext.ip)
    callLayout.ss callLayout.upper
  let callStored := storeWord callBefore .ss
    ((evalApplicationPrep3 before).regs .sp-2)
    callNext.ip
  have runtime4Target := runtime4.application_control_frame
    (after := setIp callStored
      (callNext.ip+BitVec.ofNat 16 0xff2c))
    (by simp [callStored,setIp])
  have runtimeOut : RuntimePatchesLoaded image
      (evalApplicationPrep4 before) := by
    simpa [evalApplicationPrep4,evalApplicationPrep3,evalApplicationPrep2,
      evalApplicationPrep1,SectorLisp.X86.execute,callNext,callBefore,
      callStored] using runtime4Target
  have repOut := fullImage_evalApplication_representation
    application.representation application.entry ss lower upper finalHeap atomicBelow
  have frame := eval_application_prep_frame before
  have post : FullImageEvalApplicationEvlisPre image semantic before
      (evalApplicationPrep4 before) function arguments environment :=
    ⟨repOut,runtimeOut,
      (congrFun frame.2.2.2.2.2.2.1 .cs).trans cs,
      (congrFun frame.2.2.2.2.2.2.1 .ss).trans ss,
      (by simp [evalApplicationPrep4,evalApplicationPrep3,
        evalApplicationPrep2,evalApplicationPrep1,SectorLisp.X86.execute,
        setReg,setIp,storeWord,setMemory,application.entry]),
      frame.2.1.trans application.argumentWord,application.argumentBound,
      application.functionBound,environmentBound,
      (eval_application_saved_function application.entry ss lower upper).trans
        application.functionWord,
      (eval_application_saved_mark application.entry ss lower upper).trans
        application.representation.heap.frontier,
      (eval_application_saved_environment application.entry ss lower upper).trans
        environmentWord,
      eval_application_prep_return application.entry,frame.1,frame.2.2.1,
      frame.2.2.2.2.1,frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2⟩
  exact ⟨trace,post⟩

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

theorem fullCompile_evalApplicationPrelude_compose {text : String}
    {image : Image} {semantic : AssemblyLisp.EvalState}
    {start headerStart before : State} {function arguments environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (prefixSteps : ArchitectureCore.Steps 22 start before)
    (runtime : RuntimePatchesLoaded image before)
    (application : FullImageEvalApplicationEntryPost image semantic
      headerStart before function arguments)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : before.segments .ss = 0x7c0)
    (environmentWord : before.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (lower : 520 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr,
      semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8) :
    ArchitectureCore.Steps 26 start (evalApplicationPrep4 before) ∧
      FullImageEvalApplicationEvlisPre image semantic before
        (evalApplicationPrep4 before) function arguments environment := by
  have prep := fullCompile_evalApplicationPrelude_execution compiled runtime
    application cs ss environmentWord environmentBound lower upper atomicBelow
  exact ⟨by simpa using architectureSteps_append prefixSteps prep.1,prep.2⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_evalApplicationPrelude_value
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationPrelude_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalApplication_step_429
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalApplication_step_430
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalApplication_step_431
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalApplication_step_432
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationPrelude_execution
#print axioms SlispCompiler.Correctness.fullCompile_evalApplicationPrelude_compose
