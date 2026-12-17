import SlispCompiler.Correctness.FullNativeLabel4Branch
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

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

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_stack_layout
#print axioms SlispCompiler.Correctness.fullCompile_stackBoundary_bytes
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_stackBoundaryWord
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_stackBoundaryWord
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_carry_false
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_carry_false
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_guard_success
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_guard_success
