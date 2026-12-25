import SlispCompiler.Correctness.FullImageFreshGcDataFrame
import SectorLisp.X86.GcRecursiveMachine

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/-- The machine facts at the first recursive GC entry in a full compiler
image.  This deliberately uses the patched/native image views instead of the
legacy `RuntimeCodeLoaded`/`GcEnvironment`, whose CS is fixed to 0x07c0. -/
structure FullImageGcRecursiveEntry (image : Image) (st : State) (h : Heap)
    (mark base next : Nat) (root : Ptr) (returnIp : Nat) : Prop where
  staged : StagedHeap st h mark base next
  runtimeWrites : RuntimePatchesLoaded image st
  nativeCode : CodeBytesLoaded image st
  dataBytes : DataBytesLoaded image st
  ip : st.ip = BitVec.ofNat 16 304
  rootWord : st.regs .di = encodePtr root
  rootBound : PtrInHeap base root
  markWord : st.regs .dx = encodeCell mark
  codeSegment : st.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : st.segments .ds = 0x7c0
  stackSegment : st.segments .ss = 0x7c0
  stackLower : 512 ≤ (st.regs .sp).toNat
  stackUpper : (st.regs .sp).toNat + 1 < 32768
  returnAddress : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 returnIp

/-- A recursive raw304 entry supplies the same concrete routing contract as
the semantic GC wrapper once the two deliberately owned resources are passed
explicitly.  No Eval representation or successful recursive history is
reconstructed here. -/
theorem FullImageGcRecursiveEntry.toFullImageGcRaw304Pre
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next : Nat} {root : Ptr} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageGcRecursiveEntry image st h mark base next root returnIp)
    (dataBytes : DataBytesLoaded image st)
    (stackFloor : 16416 ≤ (st.regs .sp).toNat) :
    FullImageGcRaw304Pre image st (encodePtr root) (encodeCell mark) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  refine ⟨entry.nativeCode,entry.runtimeWrites,dataBytes,entry.codeSegment,?_,
    entry.ip,stackFloor,entry.rootWord,entry.markWord⟩
  simpa [addresses.dataSegment] using entry.dataSegment

/-- Minimal recursive-machine resources at the actual raw308 fresh-cell
target.  Unlike `FullImageFreshGcPre`, this contract contains no Eval state and
keeps the source heap/cell facts supplied by decomposition of the given
`copyRun`. -/
structure FullImageGcRecursiveFreshPre (image : Image) (st : State) (h : Heap)
    (mark base next a : Nat) (car cdr : Ptr) : Prop where
  staged : StagedHeap st h mark base next
  runtimeWrites : RuntimePatchesLoaded image st
  nativeCode : CodeBytesLoaded image st
  dataBytes : DataBytesLoaded image st
  ip : st.ip = BitVec.ofNat 16 308
  rootWord : st.regs .di = encodeCell a
  source : h a = some (car,cdr)
  inSource : a < base
  newCell : mark ≤ a
  markWord : st.regs .dx = encodeCell mark
  codeSegment : st.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : st.segments .ds = 0x7c0
  stackSegment : st.segments .ss = 0x7c0
  bx : st.regs .bx = 2
  si : st.regs .si = encodeCell base
  direction : st.flags.direction = false
  stackFloor : 16416 ≤ (st.regs .sp).toNat
  stackUpper : (st.regs .sp).toNat + 1 < 32768

/-- The actual raw308 PUSH step and its staged-heap preservation need no Eval
representation. -/
theorem FullImageGcRecursiveFreshPre.step_308
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    ArchitectureCore.Step st (gcFresh308After st) ∧
    StagedHeap (gcFresh308After st) h mark base next := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  have step := runtimeOriginalWindow_gcFresh_step_308
    ((fullCompile_gcFresh_originalWindow compiled pre.runtimeWrites).subwindow
      (skip := 0) (kept := 6) (by omega)) pre.codeSegment pre.ip
  have spNat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := by
    refine ⟨pre.staged.ds,pre.stackSegment,?_,?_⟩
    · change 512 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [spNat]
      omega
    · change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
      rw [spNat]
      omega
  let before := setReg (setIp st (st.ip+2)) .sp (st.regs .sp-2)
  have stagedBefore : StagedHeap before h mark base next :=
    stagedHeap_frame pre.staged rfl rfl (by simp [before,setReg,setIp])
  have layoutBefore : FullImageDataStackWordLayout before (st.regs .sp-2) :=
    ⟨layout.ds,layout.ss,layout.lower,layout.upper⟩
  have stored := fullImageDataStack_stagedHeap_store stagedBefore layoutBefore
    (readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
  refine ⟨step,?_⟩
  simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,before] using stored

/-- The raw308 PUSH followed by raw310 MOV loads the source car into DI while
preserving the staged heap. -/
theorem FullImageGcRecursiveFreshPre.steps_308_310
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    let afterPush := gcFresh308After st
    let afterMov := gcFresh310After afterPush
    ArchitectureCore.Steps 2 st afterMov ∧
    StagedHeap afterMov h mark base next ∧
    afterMov.regs .di = encodePtr car ∧
    afterMov.regs .sp = st.regs .sp-2 := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  dsimp only
  have firstPair := pre.step_308 compiled
  have first := firstPair.1
  have stagedPush := firstPair.2
  have window := fullCompile_gcFresh_originalWindow compiled pre.runtimeWrites
  have sp2Nat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have pushUpper : (st.regs .sp-2).toNat+1 < 32768 := by
    change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [sp2Nat]
    omega
  let pushBefore := setReg (setIp st (st.ip+2)) .sp (st.regs .sp-2)
  have windowPushStore := window.fullImage_stack_store
    (fullCompile_loaderCertificate compiled).addresses.executionSegment
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using pre.stackSegment)
    pushUpper (by omega : 308+7 ≤ 65536)
  have windowPush : RuntimeOriginalWindowLoaded image (gcFresh308After st)
      308 7 := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using windowPushStore
  have csPush : (gcFresh308After st).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using pre.codeSegment
  have ipPush : (gcFresh308After st).ip = BitVec.ofNat 16 310 := by
    simp [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,pre.ip]
  have second := runtimeOriginalWindow_gcFresh_step_310 windowPush csPush ipPush
  have diPush : (gcFresh308After st).regs .di = encodeCell a := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using pre.rootWord
  have fieldsPush : MachineCell (gcFresh308After st) (encodeCell a)
      (encodePtr car) (encodePtr cdr) := by
    simpa only [if_pos pre.inSource] using
      stagedPush.encoded a car cdr pre.source
  have diMov : (gcFresh310After (gcFresh308After st)).regs .di =
      encodePtr car := by
    change loadWord (gcFresh308After st) .ds
      ((gcFresh308After st).regs .di+0+0) = encodePtr car
    simpa [diPush] using fieldsPush.1
  have stagedMov : StagedHeap (gcFresh310After (gcFresh308After st)) h
      mark base next := by
    apply stagedHeap_frame stagedPush <;>
      simp [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        setReg,setIp]
  have spMov : (gcFresh310After (gcFresh308After st)).regs .sp =
      st.regs .sp-2 := by
    simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory]
  exact ⟨.succ first (.succ second (.zero _)),stagedMov,diMov,spMov⟩

/-- The complete raw308 PUSH/MOV/CALL control prefix reaches the recursive
raw304 entry, preserves the staged heap, and consumes exactly four stack
bytes. -/
theorem FullImageGcRecursiveFreshPre.steps_308_310_312_control
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    let afterPush := gcFresh308After st
    let afterMov := gcFresh310After afterPush
    let child := gcFresh312After afterMov
    ArchitectureCore.Steps 3 st child ∧
    StagedHeap child h mark base next ∧
    child.regs .di = encodePtr car ∧
    child.ip = BitVec.ofNat 16 304 ∧
    child.regs .sp = st.regs .sp-4 := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  dsimp only
  have firstTwo := pre.steps_308_310 compiled
  have window := fullCompile_gcFresh_originalWindow compiled pre.runtimeWrites
  have sp2Nat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have pushUpper : (st.regs .sp-2).toNat+1 < 32768 := by
    change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [sp2Nat]
    omega
  let pushBefore := setReg (setIp st (st.ip+2)) .sp (st.regs .sp-2)
  have windowPushStore := window.fullImage_stack_store
    (fullCompile_loaderCertificate compiled).addresses.executionSegment
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using pre.stackSegment)
    pushUpper (by omega : 308+7 ≤ 65536)
  have windowPush : RuntimeOriginalWindowLoaded image (gcFresh308After st)
      308 7 := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using windowPushStore
  have windowMov : RuntimeOriginalWindowLoaded image
      (gcFresh310After (gcFresh308After st)) 308 7 := by
    simpa [RuntimeOriginalWindowLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using windowPush
  have csMov : (gcFresh310After (gcFresh308After st)).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using pre.codeSegment
  have ipMov : (gcFresh310After (gcFresh308After st)).ip =
      BitVec.ofNat 16 312 := by
    simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory,pre.ip]
  have third := runtimeOriginalWindow_gcFresh_step_312 windowMov csMov ipMov
  have spMov := firstTwo.2.2.2
  have sp4Nat := word_decrement_toNat (st.regs .sp) 4 (by omega)
  have callOffset :
      (gcFresh310After (gcFresh308After st)).regs .sp-2 = st.regs .sp-4 := by
    rw [spMov]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  have callUpper :
      ((gcFresh310After (gcFresh308After st)).regs .sp-2).toNat+1 <
        32768 := by
    rw [callOffset]
    change (st.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [sp4Nat]
    omega
  have ssMov : (gcFresh310After (gcFresh308After st)).segments .ss =
      (0x7c0 : Word) := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using pre.stackSegment
  let callBefore := setReg
    (setIp (gcFresh310After (gcFresh308After st))
      ((gcFresh310After (gcFresh308After st)).ip+3)) .sp
    ((gcFresh310After (gcFresh308After st)).regs .sp-2)
  have stagedBefore : StagedHeap callBefore h mark base next :=
    stagedHeap_frame firstTwo.2.1 rfl rfl (by simp [callBefore,setReg,setIp])
  have layoutBefore : FullImageDataStackWordLayout callBefore
      ((gcFresh310After (gcFresh308After st)).regs .sp-2) := by
    refine ⟨?_,?_,?_,callUpper⟩
    · simpa [callBefore,setReg,setIp] using firstTwo.2.1.ds
    · simpa [callBefore,setReg,setIp] using ssMov
    · rw [callOffset]
      change 512 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      omega
  have stagedStore := fullImageDataStack_stagedHeap_store stagedBefore
    layoutBefore ((gcFresh310After (gcFresh308After st)).ip+3)
  have stagedCall : StagedHeap
      (gcFresh312After (gcFresh310After (gcFresh308After st))) h
      mark base next := by
    exact stagedHeap_frame
      (out := gcFresh312After (gcFresh310After (gcFresh308After st)))
      stagedStore rfl rfl rfl
  have childSp :
      (gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp =
        st.regs .sp-4 := by
    calc
      _ = (gcFresh310After (gcFresh308After st)).regs .sp-2 := by
        simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
          LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
          storeWord_regs,setReg,setIp]
      _ = st.regs .sp-4 := callOffset
  refine ⟨?_,stagedCall,?_,?_,childSp⟩
  · cases firstTwo.1 with
    | succ first rest =>
      cases rest with
      | succ second rest =>
        cases rest with
        | zero => exact .succ first (.succ second (.succ third (.zero _)))
  · simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory] using firstTwo.2.2.1
  · simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,ipMov]

/-- Both concrete stack stores preserve the compiler runtime, native code and
data-image byte views at the recursive child entry. -/
theorem FullImageGcRecursiveFreshPre.byteViews_308_310_312
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After st))
    RuntimePatchesLoaded image child ∧ CodeBytesLoaded image child ∧
      DataBytesLoaded image child := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  dsimp only
  have control := pre.steps_308_310_312_control compiled
  have sp2Nat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have pushUpper : (st.regs .sp-2).toNat+1 < 32768 := by
    change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [sp2Nat]
    omega
  let pushBefore := setReg (setIp st (st.ip+2)) .sp (st.regs .sp-2)
  have pushLayout : FullImageDataStackWordLayout pushBefore
      (st.regs .sp-2) := by
    refine ⟨?_,?_,?_,pushUpper⟩
    · simpa [pushBefore,setReg,setIp] using pre.staged.ds
    · simpa [pushBefore,setReg,setIp] using pre.stackSegment
    · change 512 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2Nat]
      omega
  have runtimePushStore := pre.runtimeWrites.fullImage_stack_store compiled
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using pre.stackSegment) pushUpper
  have runtimePush : RuntimePatchesLoaded image (gcFresh308After st) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore] using runtimePushStore
  have codePushStore := pre.nativeCode.fullImage_stack_store compiled
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using pre.stackSegment) pushUpper
  have codePush : CodeBytesLoaded image (gcFresh308After st) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore] using codePushStore
  have dataPushStore := pre.dataBytes.fullImage_stack_store compiled
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    pushLayout (by
      change 4096 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2Nat]
      omega)
  have dataPush : DataBytesLoaded image (gcFresh308After st) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore] using dataPushStore
  have runtimeMov : RuntimePatchesLoaded image
      (gcFresh310After (gcFresh308After st)) := by
    simpa [RuntimePatchesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using runtimePush
  have codeMov : CodeBytesLoaded image
      (gcFresh310After (gcFresh308After st)) := by
    simpa [CodeBytesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using codePush
  have dataMov : DataBytesLoaded image
      (gcFresh310After (gcFresh308After st)) := by
    simpa [DataBytesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using dataPush
  have spMov := (pre.steps_308_310 compiled).2.2.2
  have sp4Nat := word_decrement_toNat (st.regs .sp) 4 (by omega)
  have callOffset :
      (gcFresh310After (gcFresh308After st)).regs .sp-2 = st.regs .sp-4 := by
    rw [spMov]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  have callUpper :
      ((gcFresh310After (gcFresh308After st)).regs .sp-2).toNat+1 <
        32768 := by
    rw [callOffset]
    change (st.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [sp4Nat]
    omega
  have ssMov : (gcFresh310After (gcFresh308After st)).segments .ss =
      (0x7c0 : Word) := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using pre.stackSegment
  let callBefore := setReg
    (setIp (gcFresh310After (gcFresh308After st))
      ((gcFresh310After (gcFresh308After st)).ip+3)) .sp
    ((gcFresh310After (gcFresh308After st)).regs .sp-2)
  have callLayout : FullImageDataStackWordLayout callBefore
      ((gcFresh310After (gcFresh308After st)).regs .sp-2) := by
    refine ⟨?_,?_,?_,callUpper⟩
    · simpa [callBefore,setReg,setIp] using (pre.steps_308_310 compiled).2.1.ds
    · simpa [callBefore,setReg,setIp] using ssMov
    · rw [callOffset]
      change 512 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      omega
  have runtimeCallStore := runtimeMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After st)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After st)).ip+3)
    (by simpa [callBefore,setReg,setIp] using ssMov) callUpper
  have codeCallStore := codeMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After st)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After st)).ip+3)
    (by simpa [callBefore,setReg,setIp] using ssMov) callUpper
  have dataCallStore := dataMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After st)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After st)).ip+3)
    callLayout (by
      rw [callOffset]
      change 4096 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      omega)
  refine ⟨?_,?_,?_⟩
  · intro offset byte member
    change (storeWord callBefore .ss
      ((gcFresh310After (gcFresh308After st)).regs .sp-2)
      ((gcFresh310After (gcFresh308After st)).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 offset)) = byte
    exact runtimeCallStore offset byte member
  · intro i byte selected
    change (storeWord callBefore .ss
      ((gcFresh310After (gcFresh308After st)).regs .sp-2)
      ((gcFresh310After (gcFresh308After st)).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact codeCallStore i byte selected
  · intro offset byte member
    change (storeWord callBefore .ss
      ((gcFresh310After (gcFresh308After st)).regs .sp-2)
      ((gcFresh310After (gcFresh308After st)).ip+3)).memory
        (physical (BitVec.ofNat 16 image.layout.segment)
          (BitVec.ofNat 16 offset)) = byte
    exact dataCallStore offset byte member

/-- The common eight-step fresh relocation preserves every resource needed by
the raw308 PUSH/MOV/CALL prefix.  External-label correctness identifies the
resolved target with the actual runtime offset 308. -/
theorem FullImageGcRecursiveEntry.toFresh308Pre
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageGcRecursiveEntry image st h mark base next (.cell a)
      returnIp)
    (dataBytes : DataBytesLoaded image st)
    (entryFloor : 16416 ≤ (st.regs .sp).toNat)
    (bx : st.regs .bx = 2)
    (si : st.regs .si = encodeCell base)
    (direction : st.flags.direction = false)
    (source : h a = some (car,cdr))
    (newCell : mark ≤ a) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let landed := fullImageGcFreshRouteAfter st target 308
      ArchitectureCore.Steps 8 st landed ∧
      FullImageGcRecursiveFreshPre image landed h mark base next a car cdr := by
  have routePre := entry.toFullImageGcRaw304Pre compiled dataBytes entryFloor
  have baseBound : base < 8192 := by
    have := entry.staged.lower
    have := entry.staged.capacity
    omega
  have fresh : ¬ (encodePtr (.cell a)).toNat < (encodeCell mark).toNat := by
    intro oldWord
    have old : OldPtr mark (.cell a) :=
      (gc_unsigned_test baseBound entry.staged.order entry.rootBound).1 oldWord
    change a < mark at old
    omega
  obtain ⟨target,freshTarget,found,freshFound,steps,landedIp⟩ :=
    routePre.gc_fresh_relocation compiled fresh
  have raw := fullCompile_rawGcLabels compiled
  have freshTargetEq : freshTarget = 308 := by
    rw [raw.2] at freshFound
    exact (Except.ok.inj freshFound).symm
  subst freshTarget
  let landed := fullImageGcFreshRouteAfter st target 308
  have frame := fullImageGcFreshRouteAfter_readonly st target 308
  have memory : landed.memory = st.memory := frame.memory
  have segments : landed.segments = st.segments := frame.segments
  have registers : landed.regs = st.regs := frame.registers
  have staged : StagedHeap landed h mark base next :=
    stagedHeap_frame entry.staged (congrFun segments .ds) memory
      (congrFun registers .cx)
  have runtimeWrites : RuntimePatchesLoaded image landed := by
    intro offset byte selected
    rw [memory]
    exact entry.runtimeWrites offset byte selected
  have nativeCode : CodeBytesLoaded image landed := by
    intro i byte selected
    rw [memory]
    exact entry.nativeCode i byte selected
  have dataAt : DataBytesLoaded image landed := by
    intro offset byte selected
    rw [memory]
    exact dataBytes offset byte selected
  refine ⟨target,found,steps,?_,runtimeWrites,nativeCode,dataAt,landedIp,?_,source,
    entry.rootBound,newCell,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact staged
  · simpa only [landed,frame.registers,encodePtr] using entry.rootWord
  · simpa only [landed,frame.registers,encodePtr] using entry.markWord
  · simpa only [landed,frame.segments] using entry.codeSegment
  · simpa only [landed,frame.segments] using entry.dataSegment
  · simpa only [landed,frame.segments] using entry.stackSegment
  · simpa only [landed,frame.registers,encodePtr] using bx
  · simpa only [landed,frame.registers,encodePtr] using si
  · exact frame.direction.trans direction
  · simpa only [landed,frame.registers,encodePtr] using entryFloor
  · simpa only [landed,frame.registers,encodePtr] using entry.stackUpper

/-- The semantic datum which is not present in the fresh-cell prefix contract.
It is exactly what supplies a well-founded recursive fuel and finite heap/stack
budgets; no successful recursive history is hidden in this definition. -/
def FullImageGcRecursiveMeasure (h : Heap) (root : Ptr)
    (base fuel stack : Nat) : Prop :=
  ∃ value : Value, Represents h root value ∧ value.depth < fuel ∧
    512 + 4 * fuel ≤ stack ∧ base + value.cells < 8192

/-- Stack budget closed under the concrete four-byte PUSH/CALL recursive
prefix.  A mere conjunction of the 16416 guard floor and the legacy
`512+4*fuel` budget is not closed under recursion. -/
def FullImageGcRecursiveStackBudget (fuel : Nat) (st : State) : Prop :=
  16416 + 4 * fuel ≤ (st.regs .sp).toNat

theorem FullImageGcRecursiveStackBudget.entryFloor {fuel : Nat} {st : State}
    (budget : FullImageGcRecursiveStackBudget fuel st) :
    16416 ≤ (st.regs .sp).toNat := by
  unfold FullImageGcRecursiveStackBudget at budget
  omega

theorem FullImageGcRecursiveStackBudget.legacy {fuel : Nat} {st : State}
    (budget : FullImageGcRecursiveStackBudget fuel st) :
    512 + 4 * fuel ≤ (st.regs .sp).toNat := by
  unfold FullImageGcRecursiveStackBudget at budget
  omega

theorem FullImageGcRecursiveStackBudget.afterFour
    {fuel : Nat} {before child : State}
    (budget : FullImageGcRecursiveStackBudget (fuel+1) before)
    (childSp : child.regs .sp = before.regs .sp-4) :
    FullImageGcRecursiveStackBudget fuel child := by
  unfold FullImageGcRecursiveStackBudget at budget ⊢
  rw [childSp]
  change 16416 + 4 * fuel ≤ (before.regs .sp-BitVec.ofNat 16 4).toNat
  rw [word_decrement_toNat (before.regs .sp) 4 (by omega)]
  omega

/-- Concrete witness that the former split premises were insufficient for a
recursive child guard. -/
theorem legacyFloor_not_recursive_closed :
    512 + 4 * 1 ≤ 16416 ∧ 16416 ≤ 16416 ∧ ¬ 16416 ≤ 16416-4 := by
  omega

/-- A full-image recursive postcondition, stated independently of the still
missing generalized recursive-machine theorem.  In particular, the staged
heap and both executable byte views must be derived from the actual trace. -/
structure FullImageGcRecursivePost (image : Image) (before out : State)
    (h : Heap) (mark base initialNext finalNext steps : Nat)
    (root : Ptr) : Prop where
  trace : ArchitectureCore.Steps steps before out
  nextLower : initialNext ≤ finalNext
  staged : StagedHeap out h mark base finalNext
  runtimeWrites : RuntimePatchesLoaded image out
  nativeCode : CodeBytesLoaded image out
  rootWord : out.regs .ax = encodeGcPtr mark base root
  sp : out.regs .sp = before.regs .sp + 2
  returned : out.ip = loadWord before .ss (before.regs .sp)
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → reg ≠ .cx →
    out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  outsideBytes : ∀ p : Address,
    GcOutside before initialNext finalNext steps p → out.memory p = before.memory p

/-- The generalized full-image post preserves every caller word above the
recursive frame.  This is the machine fact needed to recover the saved cdr;
it does not assume a successful following cdr call. -/
theorem FullImageGcRecursivePost.callerWord
    {image : Image} {before out : State} {h : Heap}
    {mark base initialNext finalNext steps : Nat} {root : Ptr}
    (post : FullImageGcRecursivePost image before out h mark base initialNext
      finalNext steps root)
    (stackSegment : before.segments .ss = 0x7c0)
    {offset : Word} (above : (before.regs .sp).toNat ≤ offset.toNat)
    (below : offset.toNat + 1 < 32768) :
    loadWord out .ss offset = loadWord before .ss offset := by
  let p := physical (before.segments .ss) offset
  have point : p.toNat = 31744 + offset.toNat := by
    change (physical (before.segments .ss) offset).toNat = _
    rw [stackSegment, physical_boot_toNat]
  have next : (p+1).toNat = p.toNat+1 := address_next_toNat (by omega)
  change read16 out.memory (physical (out.segments .ss) offset) =
    read16 before.memory p
  rw [post.segments]
  change read16 out.memory p = read16 before.memory p
  unfold read16
  rw [post.outsideBytes p (Or.inr (Or.inl ⟨by omega,by omega⟩)),
    post.outsideBytes (p+1) (Or.inr (Or.inl ⟨by omega,by omega⟩))]

theorem gcFresh312After_return_word (st : State) :
    loadWord (gcFresh312After st) .ss ((gcFresh312After st).regs .sp) =
      st.ip + 3 := by
  let before := setReg (setIp st (st.ip+3)) .sp (st.regs .sp-2)
  have stored := stack_store_here (st := before)
    (offset := st.regs .sp-2) (st.ip+3)
  simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,before,
    setReg,setIp,storeWord_regs,loadWord] using stored

/-- The recursive fresh prefix packages a genuine child entry together with
all non-structural premises needed by the exact predecessor-fuel IH. -/
theorem FullImageGcRecursiveFreshPre.childEntry
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a fuel : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr)
    (parentBudget : FullImageGcRecursiveStackBudget (fuel+1) st) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After st))
    ArchitectureCore.Steps 3 st child ∧
    FullImageGcRecursiveEntry image child h mark base next car 315 ∧
    DataBytesLoaded image child ∧
    child.regs .bx = 2 ∧ child.regs .si = encodeCell base ∧
    child.flags.direction = false ∧
    FullImageGcRecursiveStackBudget fuel child := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  dsimp only
  have control := pre.steps_308_310_312_control compiled
  have views := pre.byteViews_308_310_312 compiled
  let child := gcFresh312After (gcFresh310After (gcFresh308After st))
  have childBound : PtrInHeap base car :=
    (pre.staged.sourceChildren a car cdr pre.inSource pre.source).1
  have dx : child.regs .dx = encodeCell mark := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.markWord
  have cs : child.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.codeSegment
  have ds : child.segments .ds = (0x7c0 : Word) := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.dataSegment
  have ss : child.segments .ss = (0x7c0 : Word) := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.stackSegment
  have lower : 512 ≤ (child.regs .sp).toNat := by
    have floor := parentBudget.entryFloor
    rw [control.2.2.2.2]
    change 512 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
    rw [word_decrement_toNat (st.regs .sp) 4 (by omega)]
    omega
  have upper : (child.regs .sp).toNat + 1 < 32768 := by
    rw [control.2.2.2.2]
    change (st.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [word_decrement_toNat (st.regs .sp) 4 (by omega)]
    omega
  have returned : loadWord child .ss (child.regs .sp) =
      BitVec.ofNat 16 315 := by
    change loadWord
      (gcFresh312After (gcFresh310After (gcFresh308After st))) .ss
      ((gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp) = _
    rw [gcFresh312After_return_word]
    have movIp : (gcFresh310After (gcFresh308After st)).ip =
        BitVec.ofNat 16 312 := by
      simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
        gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
        FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
        storeWord,setMemory,pre.ip]
    rw [movIp]
    decide
  have bx : child.regs .bx = 2 := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.bx
  have si : child.regs .si = encodeCell base := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.si
  have direction : child.flags.direction = false := by
    simpa [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.direction
  have childBudget : FullImageGcRecursiveStackBudget fuel child :=
    parentBudget.afterFour control.2.2.2.2
  have entry : FullImageGcRecursiveEntry image child h mark base next car 315 :=
    ⟨control.2.1,views.1,views.2.1,views.2.2,control.2.2.2.1,control.2.2.1,
      childBound,dx,cs,ds,ss,lower,upper,returned⟩
  exact ⟨control.1,entry,views.2.2,bx,si,direction,childBudget⟩

/-- Distinct stack words at two concrete decrements require only the boot
stack segment and its numeric bounds.  In particular, they do not require the
legacy `GcFrameResources` code-segment equation. -/
theorem fullImageStack_decrements_apart {st : State}
    (ss : st.segments .ss = 0x7c0)
    (upper : (st.regs .sp).toNat + 1 < 32768)
    (d e : Nat) (gap : d + 2 ≤ e)
    (lower : 512 + e ≤ (st.regs .sp).toNat) :
    WordApart
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 d))
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 e)) := by
  have dn := word_decrement_toNat (st.regs .sp) d (by omega)
  have en := word_decrement_toNat (st.regs .sp) e (by omega)
  have dh :
      (physical (st.segments .ss)
        (st.regs .sp-BitVec.ofNat 16 d)).toNat =
        31744 + ((st.regs .sp).toNat-d) := by
    rw [ss,physical_boot_toNat,dn]
  have eh :
      (physical (st.segments .ss)
        (st.regs .sp-BitVec.ofNat 16 e)).toNat =
        31744 + ((st.regs .sp).toNat-e) := by
    rw [ss,physical_boot_toNat,en]
  apply wordApart_symm
  apply wordApart_of_lt
  · rw [eh]
    omega
  · rw [dh]
    omega
  · rw [dh,eh]
    omega

/-- The raw308 PUSH really saves the source cdr immediately above the CALL
return word in the recursive car frame.  This is the caller word later
recovered from the car post; no semantic cdr representation is assumed. -/
theorem FullImageGcRecursiveFreshPre.savedCdrAtChild
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next a : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After st))
    loadWord child .ss (child.regs .sp+BitVec.ofNat 16 2) = encodePtr cdr := by
  have stackFloor := pre.stackFloor
  have stackUpper := pre.stackUpper
  dsimp only
  have control := pre.steps_308_310_312_control compiled
  have fields : MachineCell st (encodeCell a) (encodePtr car)
      (encodePtr cdr) := by
    simpa only [if_pos pre.inSource] using
      pre.staged.encoded a car cdr pre.source
  have ea : st.regs .bx + st.regs .di = encodeCell a+2 := by
    rw [pre.bx,pre.rootWord]
    simp [BitVec.add_comm]
  have cdrWord : loadWord st .ds (encodeCell a+2) = encodePtr cdr := fields.2
  have cdrWord' : loadWord st .ds (encodeCell a+BitVec.ofNat 16 2) = encodePtr cdr := cdrWord
  have subEq : st.regs .sp-BitVec.ofNat 16 2-BitVec.ofNat 16 2 =
      st.regs .sp-BitVec.ofNat 16 4 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have childMemory :
      (gcFresh312After (gcFresh310After (gcFresh308After st))).memory =
        write16
          (write16 st.memory
            (physical (st.segments .ss) (st.regs .sp-2)) (encodePtr cdr))
          (physical (st.segments .ss) (st.regs .sp-4))
          (BitVec.ofNat 16 315) := by
    simp [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,
      setIp,storeWord,setMemory,ea,pre.ip]
    rw [cdrWord',subEq]
  have apart := fullImageStack_decrements_apart pre.stackSegment pre.stackUpper
    2 4 (by decide) (by have := pre.stackFloor; omega)
  have childSp :
      (gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp =
        st.regs .sp-4 := control.2.2.2.2
  have savedOffset :
      (gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp+
          BitVec.ofNat 16 2 = st.regs .sp-2 := by
    rw [childSp]
    change st.regs .sp-BitVec.ofNat 16 4+BitVec.ofNat 16 2 =
      st.regs .sp-BitVec.ofNat 16 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := pre.stackFloor
    have bound := (st.regs .sp).isLt
    omega
  have childSs :
      (gcFresh312After (gcFresh310After
        (gcFresh308After st))).segments .ss = st.segments .ss := by rfl
  change read16
    (gcFresh312After (gcFresh310After (gcFresh308After st))).memory
    (physical
      ((gcFresh312After (gcFresh310After
        (gcFresh308After st))).segments .ss)
      ((gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp+BitVec.ofNat 16 2)) = _
  rw [childSs,savedOffset,childMemory]
  change read16 (write16
    (write16 st.memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2))
      (encodePtr cdr))
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4))
    (BitVec.ofNat 16 315))
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) = encodePtr cdr
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]

/-- The three fetched full-image instructions establish the reusable recursive
entry for the car child.  The child bound comes from the staged source-cell
contract, not from a termination assumption. -/
theorem FullImageFreshGcPre.first_recursive_entry {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve mark base
      next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ArchitectureCore.Steps 3 machine child ∧
      FullImageGcRecursiveEntry image child semantic.eval.data.heap
        mark base next p 315 := by
  dsimp only
  have run := pre.steps_308_310_312 compiled ip
  have childBound : PtrInHeap base p :=
    (pre.staged.sourceChildren a p q pre.inSource pre.source).1
  have dx :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .dx =
        encodeCell mark := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.markWord
  have cs :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment
  have ds :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).segments .ds =
        (0x7c0 : Word) := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using run.2.1.ds
  have ss0 :=
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.stackSegment
  rw [(fullCompile_loaderCertificate compiled).addresses.dataSegment] at ss0
  have ss :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).segments .ss =
        (0x7c0 : Word) := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using ss0
  have spNat : (machine.regs .sp - BitVec.ofNat 16 4).toNat =
      (machine.regs .sp).toNat - 4 :=
    word_decrement_toNat (machine.regs .sp) 4 (by
      have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
      omega)
  have lower : 512 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat := by
    rw [run.2.2.2.2.2.2]
    change 512 ≤ (machine.regs .sp-BitVec.ofNat 16 4).toNat
    rw [spNat]
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
    omega
  have upper :
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat + 1 <
        32768 := by
    rw [run.2.2.2.2.2.2]
    change (machine.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [spNat]
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room.upper
    omega
  have returned : loadWord
      (gcFresh312After (gcFresh310After (gcFresh308After machine))) .ss
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp) =
        BitVec.ofNat 16 315 := by
    rw [gcFresh312After_return_word]
    have movIp : (gcFresh310After (gcFresh308After machine)).ip =
        BitVec.ofNat 16 312 := by
      simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
        gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
        FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
        storeWord,setMemory,ip]
    rw [movIp]
    decide
  have childData := pre.toFullImageGcDiPre.toFullImageGcGuardPre.dataBytes.fullImage_gcFresh_prefix
    compiled pre.staged.ds ss0
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room.upper
  exact ⟨run.1, run.2.1, run.2.2.1, run.2.2.2.1, childData,
    run.2.2.2.2.2.1, run.2.2.2.2.1, childBound, dx, cs, ds, ss,
    lower, upper, returned⟩

/-- The current precondition determines the recursive child's heap bound, but
not its representation tree.  Supplying that one missing semantic witness
constructs the exact depth fuel; the remaining inequalities stay explicit
resource obligations rather than inferred termination history. -/
theorem fullImage_recursiveMeasure_of_represents {h : Heap} {p : Ptr}
    {base stack : Nat} {v : Value} (represents : Represents h p v)
    (stackBudget : 512 + 4 * (v.depth+1) ≤ stack)
    (heapBudget : base + v.cells < 8192) :
    FullImageGcRecursiveMeasure h p base (v.depth+1) stack :=
  ⟨v,represents,by omega,stackBudget,heapBudget⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.first_recursive_entry
#print axioms SlispCompiler.Correctness.gcFresh312After_return_word
#print axioms SlispCompiler.Correctness.fullImage_recursiveMeasure_of_represents
