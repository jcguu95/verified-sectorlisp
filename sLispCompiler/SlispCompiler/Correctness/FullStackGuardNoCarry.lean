import SlispCompiler.Correctness.FullNativeLabel4Branch
import SlispCompiler.Correctness.ConsNativeProvenance
import SlispCompiler.Correctness.FullRuntimeOriginalWindow

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem architectureSteps_append {m n : Nat} {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

/-- A word write through the actual boot data segment cannot change any
    compiler-certified runtime byte in the full executable segment. -/
theorem RuntimePatchesLoaded.data_word_frame {image : Image}
    {before after : State} {offset value : Word}
    (loaded : RuntimePatchesLoaded image before)
    (addresses : FullLoaderAddressFacts image)
    (dataSegment : before.segments .ds = BitVec.ofNat 16 0x07c0)
    (memory : after.memory = write16 before.memory
      (physical (before.segments .ds) offset) value) :
    RuntimePatchesLoaded image after := by
  intro runtimeOffset byte member
  have separated := fullCodeAddress_stackWord_separated
    (addresses.runtimeOffsets runtimeOffset byte member) offset
  rw [memory,addresses.executionSegment,dataSegment]
  rw [write16_frame (by simpa using separated.1)
    (by simpa using separated.2)]
  simpa [addresses.executionSegment] using loaded runtimeOffset byte member

/-- The following LEA/XCHG/RET tail overwrites the only field changed by a
    near jump, so inserting that jump does not change the returned state. -/
private theorem consTail_after_jumpRelative_eq (machine : State)
    (displacement : Word) :
    consTail250After (consTail249After (consTail246After
      (RuntimeCore.execute false (.jumpRelative displacement) 3 machine))) =
    consTail250After (consTail249After (consTail246After machine)) := by
  rfl

/-- Preparing a full source preserves the default compiler layout. -/
theorem prepareCompiledSource_layout_satisfies
    (program : Program) (root : Ptr) (heap : Array Cell) :
    ResultSatisfies (Full.prepareCompiledSource program root heap)
      (fun source => source.layout = ({} : Layout)) := by
  simp only [Full.prepareCompiledSource,resultSatisfies_bind]
  rw [resultSatisfies_iff]
  intro image compiled
  have layout := compile_layout compiled
  cases symbolBytes program image.layout with
  | error failure => trivial
  | ok bytes =>
    change image.layout = ({} : Layout)
    exact layout

theorem prepareWithSymbols_layout_satisfies
    (text : String) (initial : SymbolTable) :
    ResultSatisfies (Full.prepareWithSymbols text initial)
      (fun source => source.layout = ({} : Layout)) := by
  simp only [Full.prepareWithSymbols,resultSatisfies_bind,
    resultSatisfies_true,resultSatisfies_ite,implies_true,and_true,
    prepareCompiledSource_layout_satisfies]

/-- Successful full compilation retains the concrete default stack bounds. -/
theorem fullCompile_stack_layout {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    image.layout.stackBottom = 16384 ∧ image.layout.stackTop = 32768 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    have sourceLayout := resultSatisfies_of_eq_ok
      (result := Full.prepareWithSymbols text Full.initialSymbols)
      (output := source) (post := fun output => output.layout = ({} : Layout))
      (prepareWithSymbols_layout_satisfies text Full.initialSymbols)
      preparedResult
    have shape := (compileImage_shape compiled).1
    rw [shape,sourceLayout]
    exact ⟨rfl,rfl⟩

/-- Successful full compilation retains the concrete heap limit. -/
theorem fullCompile_heap_layout {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    image.layout.heapLimit = 65532 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    have sourceLayout := resultSatisfies_of_eq_ok
      (result := Full.prepareWithSymbols text Full.initialSymbols)
      (output := source) (post := fun output => output.layout = ({} : Layout))
      (prepareWithSymbols_layout_satisfies text Full.initialSymbols)
      preparedResult
    have shape := (compileImage_shape compiled).1
    rw [shape,sourceLayout]

/-- The successful compiler capacity guard is retained by the final image. -/
theorem fullCompile_heapCapacity {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    pointerWord (.cell image.initialHeap.size) < image.layout.heapLimit-4 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    have capacity := compileImage_heapCapacity compiled
    have shape := compileImage_shape compiled
    rw [shape.2.2.2.2.1,shape.1]
    simpa using capacity

theorem fullCompile_stackBoundary_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    (65532,BitVec.ofNat 8 0x20) ∈ image.dataBytes ∧
      (65533,BitVec.ofNat 8 0x40) ∈ image.dataBytes := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    have sourceLayout := resultSatisfies_of_eq_ok
      (result := Full.prepareWithSymbols text Full.initialSymbols)
      (output := source) (post := fun output => output.layout = ({} : Layout))
      (prepareWithSymbols_layout_satisfies text Full.initialSymbols)
      preparedResult
    rw [compileImage_dataShape compiled,sourceLayout]
    simp [Full.boundaryDataWrites,wordBytes]

theorem fullCompile_heapBoundary_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    (65534,BitVec.ofNat 8 0xf8) ∈ image.dataBytes ∧
      (65535,BitVec.ofNat 8 0xff) ∈ image.dataBytes := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    have sourceLayout := resultSatisfies_of_eq_ok
      (result := Full.prepareWithSymbols text Full.initialSymbols)
      (output := source) (post := fun output => output.layout = ({} : Layout))
      (prepareWithSymbols_layout_satisfies text Full.initialSymbols)
      preparedResult
    rw [compileImage_dataShape compiled,sourceLayout]
    simp [Full.boundaryDataWrites,wordBytes]

/-- The compiler-installed word at DS:FFFC is the concrete stack guard. -/
theorem fullCompile_loadBiosImage_stackBoundaryWord {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have loader := loaderCorrect text image compiled
  have members := fullCompile_stackBoundary_bytes compiled
  have low := loader.2.2.2.2.2.2.2.2 65532
    (BitVec.ofNat 8 0x20) members.1
  have high := loader.2.2.2.2.2.2.2.2 65533
    (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have ds := loader.2.2.1
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment]
  rw [nextAddress,low,high]
  rfl

/-- The compiler-installed word at DS:FFFE is heapLimit-4. -/
theorem fullCompile_loadBiosImage_heapBoundaryWord {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 0xfffe) =
      BitVec.ofNat 16 65528 := by
  have loader := loaderCorrect text image compiled
  have members := fullCompile_heapBoundary_bytes compiled
  have low := loader.2.2.2.2.2.2.2.2 65534
    (BitVec.ofNat 8 0xf8) members.1
  have high := loader.2.2.2.2.2.2.2.2 65535
    (BitVec.ofNat 8 0xff) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have ds := loader.2.2.1
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65534) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65535) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment]
  rw [nextAddress,low,high]
  rfl

theorem fullCompile_nativeEntryAfterCall_stackBoundaryWord {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    loadWord (nativeEntryAfterCall image (loadBiosImage image)) .ds
      (BitVec.ofNat 16 0xfffc) = BitVec.ofNat 16 16416 := by
  have loader := loaderCorrect text image compiled
  have stackLayout := fullCompile_stack_layout compiled
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have ds := loader.2.2.1
  have sp := loader.2.2.2.1
  have ss : (loadBiosImage image).segments .ss =
      BitVec.ofNat 16 image.layout.segment := by
    simp [loadBiosImage,loadImage,setMemory]
  have stackOffset : ((loadBiosImage image).regs .sp-2).toNat = 32766 := by
    rw [sp,stackLayout.2]
    decide
  have dataPoint :
      (physical ((loadBiosImage image).segments .ds)
        (BitVec.ofNat 16 0xfffc)).toNat = 31744+65532 := by
    rw [ds,segment]
    change (physical (0x07c0 : Word) (BitVec.ofNat 16 65532)).toNat = _
    rw [physical_boot_toNat]
    decide
  have stackPoint :
      (physical ((loadBiosImage image).segments .ss)
        ((loadBiosImage image).regs .sp-2)).toNat = 31744+32766 := by
    rw [ss,segment]
    change (physical (0x07c0 : Word)
      ((loadBiosImage image).regs .sp-2)).toNat = _
    rw [physical_boot_toNat,stackOffset]
  have apart : WordApart
      (physical ((loadBiosImage image).segments .ds) (BitVec.ofNat 16 0xfffc))
      (physical ((loadBiosImage image).segments .ss)
        ((loadBiosImage image).regs .sp-2)) := by
    apply wordApart_symm
    apply wordApart_of_lt
    · rw [stackPoint]
      omega
    · rw [dataPoint]
      omega
    · rw [stackPoint,dataPoint]
      omega
  rw [nativeEntryAfterCall_loadWord_frame apart]
  exact fullCompile_loadBiosImage_stackBoundaryWord compiled

/-- At the genuine post-CALL label-4 state, the unsigned stack comparison
cannot set carry: 32766 is above the installed guard word 16416. -/
theorem fullCompile_nativeEntryAfterCall_label4_carry_false {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    (nativeLabel4AfterCmp
      (nativeEntryAfterCall image (loadBiosImage image))).flags.carry = false := by
  have loader := loaderCorrect text image compiled
  have stackLayout := fullCompile_stack_layout compiled
  have sp :
      (nativeEntryAfterCall image (loadBiosImage image)).regs .sp =
        BitVec.ofNat 16 32766 := by
    rw [(nativeEntryAfterCall_registers (image := image)
      (machine := loadBiosImage image)).2.2,loader.2.2.2.1,stackLayout.2]
    decide
  have boundary := fullCompile_nativeEntryAfterCall_stackBoundaryWord compiled
  change decide
    (((nativeEntryAfterCall image (loadBiosImage image)).regs .sp).toNat <
      (loadWord (nativeEntryAfterCall image (loadBiosImage image)) .ds
        (BitVec.ofNat 16 0xfffc)).toNat) = false
  rw [sp,boundary]
  decide

/-- The independently loaded label-6 state has the same successful guard
outcome.  This certifies the CMP outcome, not reachability of label 6. -/
theorem fullCompile_loadBiosImage_consLabel6_carry_false {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) (target : Nat) :
    (fullCompileConsLabel6AfterCmp image target).flags.carry = false := by
  have loader := loaderCorrect text image compiled
  have stackLayout := fullCompile_stack_layout compiled
  have sp : (fullCompileConsLabel6State image target).regs .sp =
      BitVec.ofNat 16 32768 := by
    simpa [fullCompileConsLabel6State,setIp,stackLayout.2] using loader.2.2.2.1
  have boundary : loadWord (fullCompileConsLabel6State image target) .ds
      (BitVec.ofNat 16 0xfffc) = BitVec.ofNat 16 16416 := by
    simpa [fullCompileConsLabel6State,setIp,loadWord] using
      fullCompile_loadBiosImage_stackBoundaryWord compiled
  change decide
    (((fullCompileConsLabel6State image target).regs .sp).toNat <
      (loadWord (fullCompileConsLabel6State image target) .ds
        (BitVec.ofNat 16 0xfffc)).toNat) = false
  rw [sp,boundary]
  decide

def fullCompileConsLabel6AfterHeapCmp (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsHeapCmpInstruction 4
    (fullCompileConsLabel6AfterGuardSkip image target)

def fullCompileConsLabel6AfterHeapBranch (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsHeapBranchInstruction 2
    (fullCompileConsLabel6AfterHeapCmp image target)

def fullCompileConsLabel6AfterHeapSkip (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullCompileConsLabel6AfterHeapBranch image target)

def fullCompileConsLabel6AfterAllocationXchg
    (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationXchgInstruction 2
    (fullCompileConsLabel6AfterHeapSkip image target)

def fullCompileConsLabel6AfterAllocationFirstStore
    (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
    (fullCompileConsLabel6AfterAllocationXchg image target)

def fullCompileConsLabel6AfterAllocationSecondStore
    (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
    (fullCompileConsLabel6AfterAllocationFirstStore image target)

def fullCompileConsLabel6AfterAllocationJump
    (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
    (fullCompileConsLabel6AfterAllocationSecondStore image target)

theorem fullCompileConsLabel6AfterHeapSkip_memory (image : Image) (target : Nat) :
    (fullCompileConsLabel6AfterHeapSkip image target).memory =
      (loadBiosImage image).memory := calc
  _ = (fullCompileConsLabel6AfterHeapBranch image target).memory :=
    nativeCons_guardSkip_memory _
  _ = (fullCompileConsLabel6AfterHeapCmp image target).memory :=
    nativeCons_heapBranch_memory _
  _ = (fullCompileConsLabel6AfterGuardSkip image target).memory :=
    nativeCons_heapCmp_memory _
  _ = (fullCompileConsLabel6AfterGuardBranch image target).memory :=
    nativeCons_guardSkip_memory _
  _ = (fullCompileConsLabel6AfterCmp image target).memory :=
    nativeCons_guardBranch_memory _
  _ = (fullCompileConsLabel6State image target).memory :=
    nativeCons_cmp_memory _
  _ = (loadBiosImage image).memory := by rfl

theorem fullCompileConsLabel6AfterHeapSkip_segments (image : Image) (target : Nat) :
    (fullCompileConsLabel6AfterHeapSkip image target).segments =
      (loadBiosImage image).segments := calc
  _ = (fullCompileConsLabel6AfterHeapBranch image target).segments :=
    nativeCons_guardSkip_segments _
  _ = (fullCompileConsLabel6AfterHeapCmp image target).segments :=
    nativeCons_heapBranch_segments _
  _ = (fullCompileConsLabel6AfterGuardSkip image target).segments :=
    nativeCons_heapCmp_segments _
  _ = (fullCompileConsLabel6AfterGuardBranch image target).segments :=
    nativeCons_guardSkip_segments _
  _ = (fullCompileConsLabel6AfterCmp image target).segments :=
    nativeCons_guardBranch_segments _
  _ = (fullCompileConsLabel6State image target).segments :=
    nativeCons_cmp_segments _
  _ = (loadBiosImage image).segments := by rfl

theorem fullCompile_consLabel6AfterGuardSkip_heapBoundaryWord {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) (target : Nat) :
    loadWord (fullCompileConsLabel6AfterGuardSkip image target) .ds
      (BitVec.ofNat 16 0xfffe) = BitVec.ofNat 16 65528 := by
  have memory : (fullCompileConsLabel6AfterGuardSkip image target).memory =
      (loadBiosImage image).memory := calc
    _ = (fullCompileConsLabel6AfterGuardBranch image target).memory :=
      nativeCons_guardSkip_memory _
    _ = (fullCompileConsLabel6AfterCmp image target).memory :=
      nativeCons_guardBranch_memory _
    _ = (fullCompileConsLabel6State image target).memory :=
      nativeCons_cmp_memory _
    _ = (loadBiosImage image).memory := by rfl
  have segments : (fullCompileConsLabel6AfterGuardSkip image target).segments =
      (loadBiosImage image).segments := calc
    _ = (fullCompileConsLabel6AfterGuardBranch image target).segments :=
      nativeCons_guardSkip_segments _
    _ = (fullCompileConsLabel6AfterCmp image target).segments :=
      nativeCons_guardBranch_segments _
    _ = (fullCompileConsLabel6State image target).segments :=
      nativeCons_cmp_segments _
    _ = (loadBiosImage image).segments := by rfl
  simp only [loadWord,read16]
  rw [memory,segments]
  exact fullCompile_loadBiosImage_heapBoundaryWord compiled

theorem fullCompile_consLabel6AfterGuardSkip_cx {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) (target : Nat) :
    (fullCompileConsLabel6AfterGuardSkip image target).regs .cx =
      encodePtr (.cell image.initialHeap.size) := by
  have registers : (fullCompileConsLabel6AfterGuardSkip image target).regs =
      (loadBiosImage image).regs := calc
    _ = (fullCompileConsLabel6AfterGuardBranch image target).regs :=
      nativeCons_guardSkip_registers _
    _ = (fullCompileConsLabel6AfterCmp image target).regs :=
      nativeCons_guardBranch_registers _
    _ = (fullCompileConsLabel6State image target).regs :=
      nativeCons_cmp_registers _
    _ = (loadBiosImage image).regs := by rfl
  rw [registers]
  exact (loaderCorrect text image compiled).2.2.2.2.1

/-- The actual initial heap frontier is strictly below the compiler-installed
    allocation boundary, so the unsigned heap comparison sets carry. -/
theorem fullCompile_consLabel6_heapCmp_carry_true {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) (target : Nat) :
    (fullCompileConsLabel6AfterHeapCmp image target).flags.carry = true := by
  rw [fullCompileConsLabel6AfterHeapCmp,nativeCons_heapCmp_carry]
  rw [fullCompile_consLabel6AfterGuardSkip_cx compiled target,
    ← pointerWord_encoded]
  rw [fullCompile_consLabel6AfterGuardSkip_heapBoundaryWord compiled target]
  have capacity := fullCompile_heapCapacity compiled
  rw [fullCompile_heap_layout compiled] at capacity
  have pointerBound : pointerWord (.cell image.initialHeap.size) < 65536 := by
    omega
  simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt pointerBound] using capacity

theorem fullCompile_nativeEntryAfterCall_label4_guard_success {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ArchitectureCore.Steps 3 (nativeEntryAfterCall image before)
        (nativeLabel4GuardExit (nativeEntryAfterCall image before)) ∧
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).ip =
        BitVec.ofNat 16 (image.entry+25) := by
  have traced := fullCompile_nativeEntryAfterCall_label4_guard_steps
    compiled resources initial loaded
  have noCarry :
      (nativeLabel4AfterCmp (nativeEntryAfterCall image before)).flags.carry =
        false := by
    rw [loaded]
    exact fullCompile_nativeEntryAfterCall_label4_carry_false compiled
  refine ⟨traced.1,?_⟩
  rcases traced.2 with taken | normal
  · cases taken.1.symm.trans noCarry
  · exact normal.2

theorem fullCompile_loadBiosImage_consLabel6_guard_success {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 2 (fullCompileConsLabel6State image target)
        (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
          (fullCompileConsLabel6AfterCmp image target)) ∧
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
          (fullCompileConsLabel6AfterCmp image target)).ip =
        BitVec.ofNat 16 (target+6) := by
  obtain ⟨target,found,cmpStep,branchStep⟩ :=
    fullCompile_loadBiosImage_consLabel6_cmp_guardBranch_steps compiled
  refine ⟨target,found,.succ cmpStep (.succ branchStep (.zero _)),?_⟩
  rw [nativeCons_guardBranch_ip,
    fullCompile_loadBiosImage_consLabel6_carry_false compiled target]
  simp [fullCompileConsLabel6AfterCmp,fullCompileConsLabel6State,
    nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute,setIp,setFlags,
    BitVec.ofNat_add_ofNat,Nat.add_assoc]

/-- For every successfully compiled image, the actual loaded label-6 prefix
    executes both successful guards and reaches the first allocation
    instruction.  This theorem covers six decoded architectural steps and
    deliberately stops before proving the allocation body. -/
theorem fullCompile_loadBiosImage_consLabel6_guards_to_allocation
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target overflowTarget,
      lookupLabel image.labels 6 = .ok target ∧
      lookupLabel image.labels 2 = .ok overflowTarget ∧
      ArchitectureCore.Steps 6
        (fullCompileConsLabel6State image target)
        (fullCompileConsLabel6AfterHeapSkip image target) ∧
      (fullCompileConsLabel6AfterHeapSkip image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12) := by
  obtain ⟨target,overflowTarget,found,overflowFound,baseBound,code⟩ :=
    fullCompile_nativeConsHeapBranchCode compiled
  obtain ⟨cmpTarget,cmpFound,cmpStep,_⟩ :=
    fullCompile_loadBiosImage_consLabel6_cmp_guardBranch_steps compiled
  have cmpSame : cmpTarget = target := by
    rw [found] at cmpFound
    exact (Except.ok.inj cmpFound).symm
  subst cmpTarget
  obtain ⟨routeTarget,routeFound,route⟩ :=
    fullCompile_loadBiosImage_consLabel6_guardSuccess_to_heapCmp compiled
  have routeSame : routeTarget = target := by
    rw [found] at routeFound
    exact (Except.ok.inj routeFound).symm
  subst routeTarget
  obtain ⟨guardStep,skipStep,ipSkip,heapCmpStep⟩ :=
    route (fullCompile_loadBiosImage_consLabel6_carry_false compiled target)
  have loader := loaderCorrect text image compiled
  have initialLoaded : CodeBytesLoaded image (loadBiosImage image) :=
    loader.2.2.2.2.2.2.1
  have heapCmpMemory :
      (fullCompileConsLabel6AfterHeapCmp image target).memory =
        (loadBiosImage image).memory := calc
    _ = (fullCompileConsLabel6AfterGuardSkip image target).memory :=
      nativeCons_heapCmp_memory _
    _ = (fullCompileConsLabel6AfterGuardBranch image target).memory :=
      nativeCons_guardSkip_memory _
    _ = (fullCompileConsLabel6AfterCmp image target).memory :=
      nativeCons_guardBranch_memory _
    _ = (fullCompileConsLabel6State image target).memory :=
      nativeCons_cmp_memory _
    _ = (loadBiosImage image).memory := by rfl
  have heapCmpSegments :
      (fullCompileConsLabel6AfterHeapCmp image target).segments =
        (loadBiosImage image).segments := calc
    _ = (fullCompileConsLabel6AfterGuardSkip image target).segments :=
      nativeCons_heapCmp_segments _
    _ = (fullCompileConsLabel6AfterGuardBranch image target).segments :=
      nativeCons_guardSkip_segments _
    _ = (fullCompileConsLabel6AfterCmp image target).segments :=
      nativeCons_guardBranch_segments _
    _ = (fullCompileConsLabel6State image target).segments :=
      nativeCons_cmp_segments _
    _ = (loadBiosImage image).segments := by rfl
  have loadedHeapCmp : CodeBytesLoaded image
      (fullCompileConsLabel6AfterHeapCmp image target) := by
    intro i byte selected
    rw [heapCmpMemory]
    exact initialLoaded i byte selected
  have csHeapCmp :
      (fullCompileConsLabel6AfterHeapCmp image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [heapCmpSegments]
    exact loader.2.1
  have ipHeapCmp :
      (fullCompileConsLabel6AfterHeapCmp image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+4) := by
    rw [fullCompileConsLabel6AfterHeapCmp,nativeCons_heapCmp_ip,ipSkip]
    simp [BitVec.ofNat_add_ofNat]
  have branchLoaded : NativeConsHeapBranchLoaded image
      (fullCompileConsLabel6AfterHeapCmp image target) target overflowTarget :=
    nativeConsHeapBranchLoaded_of_code baseBound code loadedHeapCmp
  have heapBranchStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterHeapCmp image target)
      (fullCompileConsLabel6AfterHeapBranch image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 _)
    exact nativeCons_heapBranch_step branchLoaded csHeapCmp ipHeapCmp
  have heapCarry := fullCompile_consLabel6_heapCmp_carry_true compiled target
  have ipHeapBranch :
      (fullCompileConsLabel6AfterHeapBranch image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+6) := by
    change (RuntimeCore.execute false nativeConsHeapBranchInstruction 2
      (fullCompileConsLabel6AfterHeapCmp image target)).ip = _
    exact nativeCons_heapBranch_ip_of_carry ipHeapCmp heapCarry
  have skipLoaded : NativeConsHeapSkipLoaded image
      (fullCompileConsLabel6AfterHeapBranch image target) target :=
    nativeConsHeapSkipLoaded_of_branch
      (branchLoaded.memory_frame
        (nativeCons_heapBranch_memory
          (fullCompileConsLabel6AfterHeapCmp image target)))
  have csHeapBranch :
      (fullCompileConsLabel6AfterHeapBranch image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterHeapBranch,nativeCons_heapBranch_segments]
    exact csHeapCmp
  have heapSkipStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterHeapBranch image target)
      (fullCompileConsLabel6AfterHeapSkip image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 _)
    exact nativeCons_heapSkip_step skipLoaded csHeapBranch ipHeapBranch
  have ipHeapSkip :
      (fullCompileConsLabel6AfterHeapSkip image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3
      (fullCompileConsLabel6AfterHeapBranch image target)).ip = _
    exact nativeCons_heapSkip_ip ipHeapBranch
  refine ⟨target,overflowTarget,found,overflowFound,?_,ipHeapSkip⟩
  exact .succ cmpStep (.succ guardStep (.succ skipStep
    (.succ heapCmpStep (.succ heapBranchStep (.succ heapSkipStep (.zero _))))))

/-- The actual allocation prefix executes its three heap actions and its
    relocated jump.  Together with both guards this is a ten-Step loaded-code
    path from label 6 to the original runtime tail at offset 246. -/
theorem fullCompile_loadBiosImage_consLabel6_to_runtimeTail
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target,
      lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 10
        (fullCompileConsLabel6State image target)
        (fullCompileConsLabel6AfterAllocationJump image target) ∧
      (fullCompileConsLabel6AfterAllocationJump image target).ip =
        BitVec.ofNat 16 246 ∧
      fullCompileConsLabel6AfterAllocationSecondStore image target =
        cons3 (fullCompileConsLabel6AfterHeapSkip image target) := by
  obtain ⟨target,tailTarget,found,rawFound,baseBound,code⟩ :=
    fullCompile_nativeConsAllocationCode compiled
  have tailSame : tailTarget = 246 := by
    rw [fullCompile_rawLabel246 compiled] at rawFound
    exact (Except.ok.inj rawFound).symm
  subst tailTarget
  obtain ⟨guardTarget,_overflowTarget,guardFound,_overflowFound,
      guardSteps,ipStart⟩ :=
    fullCompile_loadBiosImage_consLabel6_guards_to_allocation compiled
  have same : guardTarget = target := by
    rw [found] at guardFound
    exact (Except.ok.inj guardFound).symm
  subst guardTarget
  have certificate := fullCompile_loaderCertificate compiled
  have loader := loaderCorrect text image compiled
  have startLoaded : CodeBytesLoaded image
      (fullCompileConsLabel6AfterHeapSkip image target) := by
    intro i byte selected
    rw [fullCompileConsLabel6AfterHeapSkip_memory]
    exact loader.2.2.2.2.2.2.1 i byte selected
  have allocationLoaded : NativeConsAllocationLoaded image
      (fullCompileConsLabel6AfterHeapSkip image target) target :=
    nativeConsAllocationLoaded_of_code baseBound code startLoaded
  have startCs :
      (fullCompileConsLabel6AfterHeapSkip image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterHeapSkip_segments]
    exact loader.2.1
  have startDs :
      (fullCompileConsLabel6AfterHeapSkip image target).segments .ds =
        BitVec.ofNat 16 0x07c0 := by
    rw [fullCompileConsLabel6AfterHeapSkip_segments,loader.2.2.1,
      certificate.addresses.dataSegment]
  have codeLength :
      ((image.code.drop ((target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12)).take 9).length = 9 := by
    rw [code]
    simp [nativeConsAllocationBytes,relativeBytes,wordBytes]
  have sliceBound :
      (target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12+9 ≤ image.code.length := by
    simp only [List.length_take,List.length_drop] at codeLength
    omega
  have routeBound :
      target+(Full.stackGuard.map Asm.size).sum+21 ≤ 65536 := by
    have fullBound := certificate.addresses.codeBound
    omega
  have xchgStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterHeapSkip image target)
      (fullCompileConsLabel6AfterAllocationXchg image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 _)
    exact nativeCons_allocationXchg_step allocationLoaded startCs ipStart
  have ipXchg :
      (fullCompileConsLabel6AfterAllocationXchg image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+14) := by
    rw [fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_ip,ipStart]
    simp [BitVec.ofNat_add_ofNat]
  have loadedXchg : NativeConsAllocationLoaded image
      (fullCompileConsLabel6AfterAllocationXchg image target) target :=
    allocationLoaded.memory_frame
      (nativeCons_allocationXchg_memory _)
  have csXchg :
      (fullCompileConsLabel6AfterAllocationXchg image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_segments]
    exact startCs
  have dsXchg :
      (fullCompileConsLabel6AfterAllocationXchg image target).segments .ds =
        BitVec.ofNat 16 0x07c0 := by
    rw [fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_segments]
    exact startDs
  have firstStoreStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterAllocationXchg image target)
      (fullCompileConsLabel6AfterAllocationFirstStore image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2 _)
    exact nativeCons_allocationFirstStore_step loadedXchg csXchg ipXchg
  have ipFirst :
      (fullCompileConsLabel6AfterAllocationFirstStore image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+16) := by
    rw [fullCompileConsLabel6AfterAllocationFirstStore,
      nativeCons_allocationFirstStore_ip,ipXchg]
    simp [BitVec.ofNat_add_ofNat]
  have loadedFirst : NativeConsAllocationLoaded image
      (fullCompileConsLabel6AfterAllocationFirstStore image target) target :=
    loadedXchg.data_word_frame certificate.addresses.executionSegment dsXchg
      routeBound (nativeCons_allocationFirstStore_memory _)
  have csFirst :
      (fullCompileConsLabel6AfterAllocationFirstStore image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments]
    exact csXchg
  have dsFirst :
      (fullCompileConsLabel6AfterAllocationFirstStore image target).segments .ds =
        BitVec.ofNat 16 0x07c0 := by
    rw [fullCompileConsLabel6AfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments]
    exact dsXchg
  have secondStoreStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterAllocationFirstStore image target)
      (fullCompileConsLabel6AfterAllocationSecondStore image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2 _)
    exact nativeCons_allocationSecondStore_step loadedFirst csFirst ipFirst
  have ipSecond :
      (fullCompileConsLabel6AfterAllocationSecondStore image target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+18) := by
    rw [fullCompileConsLabel6AfterAllocationSecondStore,
      nativeCons_allocationSecondStore_ip,ipFirst]
    simp [BitVec.ofNat_add_ofNat]
  have loadedSecond : NativeConsAllocationLoaded image
      (fullCompileConsLabel6AfterAllocationSecondStore image target) target :=
    loadedFirst.data_word_frame certificate.addresses.executionSegment dsFirst
      routeBound (nativeCons_allocationSecondStore_memory _)
  have csSecond :
      (fullCompileConsLabel6AfterAllocationSecondStore image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterAllocationSecondStore,
      nativeCons_allocationSecondStore_segments]
    exact csFirst
  have jumpStep : ArchitectureCore.Step
      (fullCompileConsLabel6AfterAllocationSecondStore image target)
      (fullCompileConsLabel6AfterAllocationJump image target) := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3 _)
    exact nativeCons_allocationJump_step loadedSecond csSecond ipSecond
  have ipJump : (fullCompileConsLabel6AfterAllocationJump image target).ip =
      BitVec.ofNat 16 246 := by
    change (RuntimeCore.execute false
      (nativeConsAllocationJumpInstruction target) 3
      (fullCompileConsLabel6AfterAllocationSecondStore image target)).ip = _
    exact nativeCons_allocationJump_ip routeBound ipSecond
  have semanticPrefix :
      fullCompileConsLabel6AfterAllocationSecondStore image target =
        cons3 (fullCompileConsLabel6AfterHeapSkip image target) := by
    exact nativeCons_allocationPrefix_eq_cons3 _
  refine ⟨target,found,?_,ipJump,semanticPrefix⟩
  exact architectureSteps_append guardSteps
    (.succ xchgStep (.succ firstStoreStep
      (.succ secondStoreStep (.succ jumpStep (.zero _)))))

/-- The complete actual label-6 path continues through the original runtime
    tail and returns in the exact existing `cons6` state. -/
theorem fullCompile_loadBiosImage_consLabel6_to_cons6
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target,
      lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 13
        (fullCompileConsLabel6State image target)
        (cons6 (fullCompileConsLabel6AfterHeapSkip image target)) := by
  obtain ⟨target,found,prefixSteps,ipJump,semanticPrefix⟩ :=
    fullCompile_loadBiosImage_consLabel6_to_runtimeTail compiled
  have certificate := fullCompile_loaderCertificate compiled
  have loader := loaderCorrect text image compiled
  have patchesStart : RuntimePatchesLoaded image
      (fullCompileConsLabel6AfterHeapSkip image target) := by
    intro offset byte member
    rw [fullCompileConsLabel6AfterHeapSkip_memory]
    exact loader.2.2.2.2.2.2.2.1 offset byte member
  have patchesXchg : RuntimePatchesLoaded image
      (fullCompileConsLabel6AfterAllocationXchg image target) := by
    intro offset byte member
    rw [fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_memory]
    exact patchesStart offset byte member
  have dsXchg :
      (fullCompileConsLabel6AfterAllocationXchg image target).segments .ds =
        BitVec.ofNat 16 0x07c0 := by
    rw [fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_segments,
      fullCompileConsLabel6AfterHeapSkip_segments,loader.2.2.1,
      certificate.addresses.dataSegment]
  have patchesFirst : RuntimePatchesLoaded image
      (fullCompileConsLabel6AfterAllocationFirstStore image target) :=
    patchesXchg.data_word_frame certificate.addresses dsXchg
      (nativeCons_allocationFirstStore_memory _)
  have dsFirst :
      (fullCompileConsLabel6AfterAllocationFirstStore image target).segments .ds =
        BitVec.ofNat 16 0x07c0 := by
    rw [fullCompileConsLabel6AfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments]
    exact dsXchg
  have patchesSecond : RuntimePatchesLoaded image
      (fullCompileConsLabel6AfterAllocationSecondStore image target) :=
    patchesFirst.data_word_frame certificate.addresses dsFirst
      (nativeCons_allocationSecondStore_memory _)
  have patchesJump : RuntimePatchesLoaded image
      (fullCompileConsLabel6AfterAllocationJump image target) := by
    intro offset byte member
    rw [fullCompileConsLabel6AfterAllocationJump,
      nativeCons_allocationJump_memory]
    exact patchesSecond offset byte member
  have csJump :
      (fullCompileConsLabel6AfterAllocationJump image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [fullCompileConsLabel6AfterAllocationJump,
      nativeCons_allocationJump_segments,
      fullCompileConsLabel6AfterAllocationSecondStore,
      nativeCons_allocationSecondStore_segments,
      fullCompileConsLabel6AfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments,
      fullCompileConsLabel6AfterAllocationXchg,
      nativeCons_allocationXchg_segments,
      fullCompileConsLabel6AfterHeapSkip_segments]
    exact loader.2.1
  have tailSteps := fullCompile_consTail_steps_246_249_250 compiled
    patchesJump csJump ipJump
  have finalEq :
      consTail250After (consTail249After (consTail246After
        (fullCompileConsLabel6AfterAllocationJump image target))) =
        cons6 (fullCompileConsLabel6AfterHeapSkip image target) := calc
    _ = consTail250After (consTail249After (consTail246After
          (fullCompileConsLabel6AfterAllocationSecondStore image target))) := by
      exact consTail_after_jumpRelative_eq _ _
    _ = consTail250After (consTail249After (consTail246After
          (cons3 (fullCompileConsLabel6AfterHeapSkip image target)))) := by
      rw [semanticPrefix]
    _ = cons6 (fullCompileConsLabel6AfterHeapSkip image target) :=
      consTail246_249_250_eq_cons6 _
  refine ⟨target,found,?_⟩
  rw [← finalEq]
  exact architectureSteps_append prefixSteps tailSteps

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_stack_layout
#print axioms SlispCompiler.Correctness.fullCompile_stackBoundary_bytes
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_stackBoundaryWord
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_stackBoundaryWord
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_carry_false
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_carry_false
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_guard_success
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_guard_success
#print axioms SlispCompiler.Correctness.fullCompile_heap_layout
#print axioms SlispCompiler.Correctness.fullCompile_heapCapacity
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_heapBoundaryWord
#print axioms SlispCompiler.Correctness.fullCompile_consLabel6_heapCmp_carry_true
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_guards_to_allocation
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_to_runtimeTail
#print axioms SlispCompiler.Correctness.RuntimePatchesLoaded.data_word_frame
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_to_cons6
