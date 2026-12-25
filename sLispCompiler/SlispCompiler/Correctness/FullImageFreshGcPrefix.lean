import SlispCompiler.Correctness.FullImageFreshGcContract

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Full-image executable bytes are physically above every GC stack word.
Unlike the legacy stack/code lemma, CS and SS are intentionally different. -/
theorem fullImageExecution_stack_apart {image : Image} {st : State}
    {offset : Word}
    (executionSegment : image.executionSegment = 0x2000)
    (ss : st.segments .ss = 0x7c0)
    (upper : offset.toNat+1 < 32768) {i : Nat} (iBound : i < 65536) :
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 i) ≠
        physical (st.segments .ss) offset ∧
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 i) ≠
        physical (st.segments .ss) offset+1 := by
  have code : (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 i)).toNat = 131072+i := by
    rw [executionSegment,
      physical_ofNat_no_wrap (segment := 0x2000) (offset := i)
        (by decide) iBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 131072+i < 1048576)]
  have stack : (physical (st.segments .ss) offset).toNat =
      31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have stackBound :
      (physical (st.segments .ss) offset).toNat+1 < 1048576 := by
    rw [stack]
    omega
  have next := address_next_toNat stackBound
  constructor
  · intro equal
    have := congrArg BitVec.toNat equal
    rw [code,stack] at this
    omega
  · intro equal
    have := congrArg BitVec.toNat equal
    rw [code,next,stack] at this
    omega

theorem fullImageExecutableByte_stack_store {image : Image} {st : State}
    {offset value : Word}
    (executionSegment : image.executionSegment = 0x2000)
    (ss : st.segments .ss = 0x7c0)
    (upper : offset.toNat+1 < 32768) {i : Nat} (iBound : i < 65536) :
    (storeWord st .ss offset value).memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 i)) =
      st.memory (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 i)) := by
  have apart := fullImageExecution_stack_apart executionSegment ss upper iBound
  exact stack_store_byte_frame apart.1 apart.2

theorem RuntimeOriginalWindowLoaded.fullImage_stack_store {image : Image}
    {st : State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image st start count)
    (executionSegment : image.executionSegment = 0x2000)
    (ss : st.segments .ss = 0x7c0) {offset value : Word}
    (upper : offset.toNat+1 < 32768)
    (windowBound : start+count ≤ 65536) :
    RuntimeOriginalWindowLoaded image (storeWord st .ss offset value)
      start count := by
  intro i inside
  rw [fullImageExecutableByte_stack_store executionSegment ss upper
    (show start+i < 65536 by omega)]
  exact loaded i inside

theorem RuntimePatchesLoaded.fullImage_stack_store {text : String}
    {image : Image} {st : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image st) {offset value : Word}
    (ss : st.segments .ss = 0x7c0) (upper : offset.toNat+1 < 32768) :
    RuntimePatchesLoaded image (storeWord st .ss offset value) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro i byte member
  rw [fullImageExecutableByte_stack_store addresses.executionSegment ss upper
    (addresses.runtimeOffsets i byte member)]
  exact loaded i byte member

theorem CodeBytesLoaded.fullImage_stack_store {text : String}
    {image : Image} {st : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image st) {offset value : Word}
    (ss : st.segments .ss = 0x7c0) (upper : offset.toNat+1 < 32768) :
    CodeBytesLoaded image (storeWord st .ss offset value) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro i byte selected
  have iBound : image.layout.codeStart+i < 65536 :=
    codeOffset_lt addresses.codeBound selected
  rw [fullImageExecutableByte_stack_store addresses.executionSegment ss upper
    iBound]
  exact loaded i byte selected

/-- A boot-data byte below the actual SS word survives its two writes.  CS is
irrelevant: only the independently recorded DS and SS identities are used. -/
theorem fullImageDataStack_lower_byte {st : State} {offset value : BitVec 16}
    (layout : FullImageDataStackWordLayout st offset) {i : Nat}
    (below : i < offset.toNat) :
    (storeWord st .ss offset value).memory
        (physical (st.segments .ds) (BitVec.ofNat 16 i)) =
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 i)) := by
  have iBound : i < 65536 := by
    have := layout.upper
    omega
  have dataNat : (physical (st.segments .ds)
      (BitVec.ofNat 16 i)).toNat = 31744+i := by
    rw [layout.ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have stackNat : (physical (st.segments .ss) offset).toNat =
      31744+offset.toNat := by
    rw [layout.ss,physical_boot_toNat]
  apply stack_store_byte_frame
  · intro equal
    have same := congrArg BitVec.toNat equal
    rw [dataNat,stackNat] at same
    omega
  · intro equal
    have same := congrArg BitVec.toNat equal
    rw [dataNat,address_next_toNat (fullImageDataStack_word_bounds layout).2,
      stackNat] at same
    omega

theorem fullImageDataStack_lower_word {st : State} {offset value : BitVec 16}
    (layout : FullImageDataStackWordLayout st offset) {i : Nat}
    (below : i+1 < offset.toNat) :
    loadWord (storeWord st .ss offset value) .ds (BitVec.ofNat 16 i) =
      loadWord st .ds (BitVec.ofNat 16 i) := by
  have iBound : i+1 < 65536 := by
    have := layout.upper
    omega
  have next : physical (st.segments .ds) (BitVec.ofNat 16 i)+1 =
      physical (st.segments .ds) (BitVec.ofNat 16 (i+1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [layout.ds,address_next_toNat]
    · rw [physical_boot_toNat,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
  have ds : (storeWord st .ss offset value).segments .ds =
      st.segments .ds := by
    simp [storeWord,setMemory]
  unfold loadWord
  rw [ds]
  unfold read16
  rw [fullImageDataStack_lower_byte layout (i := i) (by omega)]
  rw [next]
  rw [fullImageDataStack_lower_byte layout (i := i+1) (by omega)]

/-- Compiler data writes occupy the symbol prefix or the heap/boundary half,
so an actual lower-half stack word cannot alter `DataBytesLoaded`. -/
theorem DataBytesLoaded.fullImage_stack_store {text : String}
    {image : Image} {st : State} (compiled : Full.compile text = .ok image)
    (loaded : DataBytesLoaded image st) {offset value : BitVec 16}
    (layout : FullImageDataStackWordLayout st offset)
    (floor : 4096 ≤ offset.toNat) :
    DataBytesLoaded image (storeWord st .ss offset value) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro i byte member
  have iBound := addresses.dataOffsets i byte member
  have range := fullCompile_dataStackRange compiled i byte member
  have dataSegmentWord : BitVec.ofNat 16 image.layout.segment =
      BitVec.ofNat 16 0x7c0 := by
    rw [addresses.dataSegment]
  have dataNat : (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 i)).toNat = 31744+i := by
    rw [dataSegmentWord,
      physical_ofNat_no_wrap (segment := 0x7c0) (offset := i)
        (by decide) iBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 31744+i < 1048576)]
  have stackNat : (physical (st.segments .ss) offset).toNat =
      31744+offset.toNat := by
    rw [layout.ss,physical_boot_toNat]
  have upper := layout.upper
  apply Eq.trans (stack_store_byte_frame (p := physical
    (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 i)) ?_ ?_)
    (loaded i byte member)
  · intro equal
    have same : 31744+i = 31744+offset.toNat := by
      calc
        31744+i = (physical (BitVec.ofNat 16 image.layout.segment)
            (BitVec.ofNat 16 i)).toNat := dataNat.symm
        _ = (physical (st.segments .ss) offset).toNat :=
          congrArg BitVec.toNat equal
        _ = 31744+offset.toNat := stackNat
    have sameOffset : i = offset.toNat := Nat.add_left_cancel same
    clear same equal dataNat stackNat
    rcases range with low | high <;> omega
  · intro equal
    have stackNextNat : (physical (st.segments .ss) offset+1).toNat =
        31745+offset.toNat := by
      calc
        _ = (physical (st.segments .ss) offset).toNat+1 :=
          address_next_toNat (fullImageDataStack_word_bounds layout).2
        _ = 31744+offset.toNat+1 := by rw [stackNat]
        _ = 31745+offset.toNat := by omega
    have same : 31744+i = 31745+offset.toNat := by
      calc
        31744+i = (physical (BitVec.ofNat 16 image.layout.segment)
            (BitVec.ofNat 16 i)).toNat := dataNat.symm
        _ = (physical (st.segments .ss) offset+1).toNat :=
          congrArg BitVec.toNat equal
        _ = 31745+offset.toNat := stackNextNat
    have sameOffsetNext : i = offset.toNat+1 := by omega
    clear same equal dataNat stackNextNat stackNat
    rcases range with low | high <;> omega

theorem PatchedRuntimeCodeLoaded.fullImage_stack_store {text : String}
    {image : Image} {st : State} (compiled : Full.compile text = .ok image)
    (loaded : PatchedRuntimeCodeLoaded image st) {offset value : BitVec 16}
    (ss : st.segments .ss = 0x7c0) (upper : offset.toNat+1 < 32768) :
    PatchedRuntimeCodeLoaded image (storeWord st .ss offset value) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  rcases loaded with ⟨byte,members,bytes⟩
  refine ⟨byte,members,?_⟩
  intro i iBound
  rw [fullImageExecutableByte_stack_store addresses.executionSegment ss upper
    (by omega : i < 65536)]
  exact bytes i iBound

/-- Runtime heap words live in the upper half, while atomic fields, symbol
records and the spare interval are below the concrete stack word. -/
theorem RuntimeSpareRep.fullImage_stack_store
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit : Nat}
    (rep : RuntimeSpareRep semantic st limit) {offset value : BitVec 16}
    (layout : FullImageDataStackWordLayout st offset)
    (spareFloor : limit < offset.toNat)
    (atomicFloor : ∀ symbol car cdr,
      semantic.eval.atomicFields symbol = some (car,cdr) →
        symbol+3 < offset.toNat) :
    RuntimeSpareRep semantic (storeWord st .ss offset value) limit := by
  have heap : MachineHeap (storeWord st .ss offset value)
      semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨rep.runtime.evaluation.heap.ds,
      rep.runtime.evaluation.heap.capacity,?_,rep.runtime.evaluation.heap.domain,
      rep.runtime.evaluation.heap.children,?_⟩
    · simpa [storeWord,setMemory] using rep.runtime.evaluation.heap.frontier
    · intro a p q found
      have bound : a < 8192 := by
        have := rep.runtime.evaluation.heap.domain a p q found
        have := rep.runtime.evaluation.heap.capacity
        omega
      have car := fullImageDataStack_store_heap_field layout bound 0
        (by decide) value
      have cdr := fullImageDataStack_store_heap_field layout bound 2
        (by decide) value
      have encoded := rep.runtime.evaluation.heap.encoded a p q found
      have carFrame : loadWord (storeWord st .ss offset value) .ds
          (encodeCell a) = loadWord st .ds (encodeCell a) := by
        simpa using car
      have cdrFrame : loadWord (storeWord st .ss offset value) .ds
          (encodeCell a+2) = loadWord st .ds (encodeCell a+2) := by
        simpa using cdr
      exact ⟨carFrame.trans encoded.1,cdrFrame.trans encoded.2⟩
  have atomic : AtomicFieldsRep semantic.eval.atomicFields
      (storeWord st .ss offset value) semantic.eval.data.next := by
    intro symbol car cdr defined
    have old := rep.runtime.evaluation.atomic symbol car cdr defined
    refine ⟨old.1,old.2.1,?_⟩
    have carFrame := fullImageDataStack_lower_word layout
      (value := value) (i := symbol) (by
        have := atomicFloor symbol car cdr defined
        omega)
    have cdrFrame := fullImageDataStack_lower_word layout
      (value := value) (i := symbol+2) (by
        have := atomicFloor symbol car cdr defined
        omega)
    have oldCar : loadWord st .ds (BitVec.ofNat 16 symbol) =
        encodePtr car := by
      simpa [encodePtr] using old.2.2.1
    have atomCarNat : (encodePtr (.atom symbol)).toNat = symbol := by
      simp [encodePtr,BitVec.toNat_ofNat]
      have symbolBound := atomicFloor symbol car cdr defined
      omega
    have atomCdrNat : (encodePtr (.atom symbol)+2).toNat = symbol+2 := by
      simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
      rw [atomCarNat]
      have symbolBound := atomicFloor symbol car cdr defined
      omega
    have atomCdrAddress : BitVec.ofNat 16 (symbol+2) =
        encodePtr (.atom symbol)+2 := by
      apply BitVec.eq_of_toNat_eq
      rw [atomCdrNat]
      simp only [BitVec.toNat_ofNat]
      have symbolBound := atomicFloor symbol car cdr defined
      omega
    have oldCdr : loadWord st .ds (BitVec.ofNat 16 (symbol+2)) =
        encodePtr cdr := by
      rw [atomCdrAddress]
      exact old.2.2.2
    constructor
    · exact carFrame.trans oldCar
    · rw [← atomCdrAddress]
      exact cdrFrame.trans oldCdr
  have evaluation : EvalMemoryRep semantic.eval
      (storeWord st .ss offset value) :=
    ⟨heap,atomic,by simpa [storeWord,setMemory] using
      rep.runtime.evaluation.cache⟩
  have symbols : SymbolScanRep (storeWord st .ss offset value) 0
      semantic.records semantic.finish := by
    apply symbol_scan_frame rep.runtime.symbols
    intro i bound
    exact fullImageDataStack_lower_byte layout (value := value)
      (by have := rep.spare.ordered; omega)
  have spare : ReaderSpareBytes (storeWord st .ss offset value)
      semantic.finish limit := by
    apply reader_spare_byte_frame rep.spare
      (by simp [storeWord,setMemory])
    intro i above below
    exact fullImageDataStack_lower_byte layout (value := value)
      (by omega)
  exact ⟨⟨evaluation,symbols⟩,spare⟩

def gcFresh310Instruction : RuntimeCore.Instruction :=
  .base (.base (.core (.mov (.reg .di)
    (.memory ⟨some .di,none,0,.ds⟩))))

def gcFresh310After (machine : State) : State :=
  RuntimeCore.execute false gcFresh310Instruction 2 machine

def gcFresh312Instruction : RuntimeCore.Instruction :=
  .base (.base (.core (.callRelative (BitVec.ofNat 16 0xfff5))))

def gcFresh312After (machine : State) : State :=
  RuntimeCore.execute false gcFresh312Instruction 3 machine

theorem runtimeOriginalWindow_gcFresh_step_310 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 308 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 310) :
    ArchitectureCore.Step machine (gcFresh310After machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 2) (kept := 2) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 2).map (fun i => binaryByte (310+i)) =
      [0x8b,0x3d] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩),2) := by
    have decoded : SectorLisp.X86.decode
        ([0x8b,0x3d] ++ (fetch machine).drop 2) =
        some (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩),2) := by
      rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base gcFresh310Instruction,2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode gcFresh310Instruction
    rw [core]
  exact ⟨.base gcFresh310Instruction,2,decoded,
    .base false gcFresh310Instruction 2 machine⟩

theorem runtimeOriginalWindow_gcFresh_step_312 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 308 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 312) :
    ArchitectureCore.Step machine (gcFresh312After machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 4) (kept := 3) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 3).map (fun i => binaryByte (312+i)) =
      [0xe8,0xf5,0xff] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 0xfff5),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,0xf5,0xff] ++ (fetch machine).drop 3) =
        some (.callRelative (BitVec.ofNat 16 0xfff5),3) := by
      rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base gcFresh312Instruction,3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode gcFresh312Instruction
    rw [core]
  exact ⟨.base gcFresh312Instruction,3,decoded,
    .base false gcFresh312Instruction 3 machine⟩

private theorem architectureSteps_three {s₀ s₁ s₂ s₃ : State}
    (h₁ : ArchitectureCore.Step s₀ s₁)
    (h₂ : ArchitectureCore.Step s₁ s₂)
    (h₃ : ArchitectureCore.Step s₂ s₃) :
    ArchitectureCore.Steps 3 s₀ s₃ :=
  .succ h₁ (.succ h₂ (.succ h₃ (.zero _)))

/-- The complete first fresh-cell prefix is fetched from the compiled runtime.
It saves cdr, loads the semantic car into DI, and performs the recursive CALL;
both staged heap representation and native/patched executable bytes survive. -/
theorem FullImageFreshGcPre.steps_308_310_312 {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat} {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve mark base
      next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    let afterPush := gcFresh308After machine
    let afterMov := gcFresh310After afterPush
    let afterCall := gcFresh312After afterMov
    ArchitectureCore.Steps 3 machine afterCall ∧
    StagedHeap afterCall semantic.eval.data.heap mark base next ∧
    RuntimePatchesLoaded image afterCall ∧
    CodeBytesLoaded image afterCall ∧
    afterCall.regs .di = encodePtr p ∧
    afterCall.ip = BitVec.ofNat 16 304 ∧
    afterCall.regs .sp = machine.regs .sp-4 := by
  dsimp only
  have firstPair := pre.step_308 compiled ip
  have first := firstPair.1
  have stagedPush := firstPair.2
  have window := fullCompile_gcFresh_originalWindow compiled
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.runtimeWrites
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have sp2Nat := word_decrement_toNat (machine.regs .sp) 2 (by
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
    omega)
  have pushUpper : (machine.regs .sp-2).toNat+1 < 32768 := by
    change (machine.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [sp2Nat]
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room.upper
    omega
  have ss := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.stackSegment
  rw [addresses.dataSegment] at ss
  let pushBefore := setReg (setIp machine (machine.ip+2)) .sp
    (machine.regs .sp-2)
  have windowPushStore := window.fullImage_stack_store
    addresses.executionSegment (st := pushBefore)
    (offset := machine.regs .sp-2)
    (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using ss)
    pushUpper (by omega : 308+7 ≤ 65536)
  have windowPush : RuntimeOriginalWindowLoaded image
      (gcFresh308After machine) 308 7 := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using windowPushStore
  have csPush : (gcFresh308After machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory]
      using pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment
  have ipPush : (gcFresh308After machine).ip = BitVec.ofNat 16 310 := by
    simp [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,ip]
  have second := runtimeOriginalWindow_gcFresh_step_310 windowPush csPush ipPush
  have candidateWord : machine.regs .di = encodeCell a := by
    rw [pre.toFullImageGcDiPre.diWord,pre.candidateCell]
    rfl
  have diPush : (gcFresh308After machine).regs .di = encodeCell a := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory]
      using candidateWord
  have fieldsPush : MachineCell (gcFresh308After machine) (encodeCell a)
      (encodePtr p) (encodePtr q) := by
    simpa only [if_pos pre.inSource] using
      stagedPush.encoded a p q pre.source
  have diMov : (gcFresh310After (gcFresh308After machine)).regs .di =
      encodePtr p := by
    change loadWord (gcFresh308After machine) .ds
      ((gcFresh308After machine).regs .di+0+0) = encodePtr p
    simpa [diPush] using fieldsPush.1
  have stagedMov : StagedHeap (gcFresh310After (gcFresh308After machine))
      semantic.eval.data.heap mark base next := by
    apply stagedHeap_frame stagedPush <;>
      simp [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        setReg,setIp]
  have windowMov : RuntimeOriginalWindowLoaded image
      (gcFresh310After (gcFresh308After machine)) 308 7 := by
    simpa [RuntimeOriginalWindowLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using windowPush
  have csMov : (gcFresh310After (gcFresh308After machine)).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
      setReg,setIp]
      using csPush
  have ipMov : (gcFresh310After (gcFresh308After machine)).ip =
      BitVec.ofNat 16 312 := by
    simp [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
      setReg,setIp,ipPush]
  have third := runtimeOriginalWindow_gcFresh_step_312 windowMov csMov ipMov
  have spMov : (gcFresh310After (gcFresh308After machine)).regs .sp =
      machine.regs .sp-2 := by
    simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory]
  have sp4Nat := word_decrement_toNat (machine.regs .sp) 4 (by
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
    omega)
  have callOffset :
      (gcFresh310After (gcFresh308After machine)).regs .sp-2 =
        machine.regs .sp-4 := by
    rw [spMov]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
    omega
  have callUpper : ((gcFresh310After (gcFresh308After machine)).regs .sp-2).toNat+1 <
      32768 := by
    rw [callOffset]
    change (machine.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [sp4Nat]
    have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room.upper
    omega
  have ssMov : (gcFresh310After (gcFresh308After machine)).segments .ss =
      (0x7c0 : Word) := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using ss
  let callBefore := setReg
    (setIp (gcFresh310After (gcFresh308After machine))
      ((gcFresh310After (gcFresh308After machine)).ip+3)) .sp
    ((gcFresh310After (gcFresh308After machine)).regs .sp-2)
  have stagedBefore : StagedHeap callBefore semantic.eval.data.heap
      mark base next := stagedHeap_frame stagedMov rfl rfl (by
    simp [callBefore,setReg,setIp])
  have layoutBefore : FullImageDataStackWordLayout callBefore
      ((gcFresh310After (gcFresh308After machine)).regs .sp-2) := by
    refine ⟨?_,?_,?_,callUpper⟩
    · simpa [callBefore,setReg,setIp] using stagedMov.ds
    · simpa [callBefore,setReg,setIp] using ssMov
    · rw [callOffset]
      change 512 ≤ (machine.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      have := pre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
      omega
  have stagedStore := fullImageDataStack_stagedHeap_store stagedBefore
    layoutBefore ((gcFresh310After (gcFresh308After machine)).ip+3)
  have stagedCall : StagedHeap
      (gcFresh312After (gcFresh310After (gcFresh308After machine)))
      semantic.eval.data.heap mark base next := by
    exact stagedHeap_frame
      (out := gcFresh312After (gcFresh310After (gcFresh308After machine)))
      stagedStore rfl rfl rfl
  have runtimePushStore :=
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.runtimeWrites.fullImage_stack_store
      compiled (st := pushBefore) (offset := machine.regs .sp-2)
      (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
      (by simpa [pushBefore,setReg,setIp] using ss)
      pushUpper
  have runtimePush : RuntimePatchesLoaded image (gcFresh308After machine) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore]
      using runtimePushStore
  have runtimeMov : RuntimePatchesLoaded image
      (gcFresh310After (gcFresh308After machine)) := by
    simpa [RuntimePatchesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using runtimePush
  have runtimeCallStore := runtimeMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After machine)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After machine)).ip+3)
    (by simpa [callBefore,setReg,setIp] using ssMov) callUpper
  have runtimeCall : RuntimePatchesLoaded image
      (gcFresh312After (gcFresh310After (gcFresh308After machine))) := by
    intro offset byte member
    change (storeWord callBefore .ss
      ((gcFresh310After (gcFresh308After machine)).regs .sp-2)
      ((gcFresh310After (gcFresh308After machine)).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 offset)) = byte
    exact runtimeCallStore offset byte member
  have codePushStore :=
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.nativeCode.fullImage_stack_store
      compiled (st := pushBefore) (offset := machine.regs .sp-2)
      (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
      (by simpa [pushBefore,setReg,setIp] using ss)
      pushUpper
  have codePush : CodeBytesLoaded image (gcFresh308After machine) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore]
      using codePushStore
  have codeMov : CodeBytesLoaded image
      (gcFresh310After (gcFresh308After machine)) := by
    simpa [CodeBytesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using codePush
  have codeCallStore := codeMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After machine)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After machine)).ip+3)
    (by simpa [callBefore,setReg,setIp] using ssMov) callUpper
  have codeCall : CodeBytesLoaded image
      (gcFresh312After (gcFresh310After (gcFresh308After machine))) := by
    intro i byte selected
    change (storeWord callBefore .ss
      ((gcFresh310After (gcFresh308After machine)).regs .sp-2)
      ((gcFresh310After (gcFresh308After machine)).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact codeCallStore i byte selected
  refine ⟨architectureSteps_three first second third,stagedCall,runtimeCall,
    codeCall,?_,?_,?_⟩
  · simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory]
      using diMov
  · simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,ipMov]
  · calc
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp =
          (gcFresh310After (gcFresh308After machine)).regs .sp-2 := by
            simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
              LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
              storeWord_regs,setReg,setIp]
      _ = machine.regs .sp-4 := callOffset

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImageExecution_stack_apart
#print axioms SlispCompiler.Correctness.RuntimePatchesLoaded.fullImage_stack_store
#print axioms SlispCompiler.Correctness.CodeBytesLoaded.fullImage_stack_store
#print axioms SlispCompiler.Correctness.fullImageDataStack_lower_byte
#print axioms SlispCompiler.Correctness.fullImageDataStack_lower_word
#print axioms SlispCompiler.Correctness.DataBytesLoaded.fullImage_stack_store
#print axioms SlispCompiler.Correctness.PatchedRuntimeCodeLoaded.fullImage_stack_store
#print axioms SlispCompiler.Correctness.RuntimeSpareRep.fullImage_stack_store
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcFresh_step_310
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcFresh_step_312
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.steps_308_310_312
