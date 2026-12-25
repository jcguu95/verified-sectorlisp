import SlispCompiler.Correctness.FullImageGetTokenEntry
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeGetTokenHead : List Asm :=
  [.label 9] ++ Full.stackGuard ++ [movReg .di .cx,.label 20]

private def nativeBeforeGetTokenHead : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174)]

private theorem resultMap_getTokenHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenHead ++ nativeGetTokenHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenHead ++ nativeGetTokenHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenHead built

theorem buildNativeAssemblyBody_getTokenHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenHead
  simpa [nativeBeforeGetTokenHead,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- Successful assembly resolves label 9 and emits the actual stack-guard
prefix there.  The six-byte view includes the decoded CMP and JB opcodes; the
twelve-byte view additionally certifies the assembler's branch trampoline. -/
theorem assemble_nativeGetToken_label9_guard_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target stackError,
      lookupLabel labels 9 = .ok target ∧
      lookupLabel labels 3 = .ok stackError ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 6 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take 12 =
        ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes stackError (target+12)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenHead built
  have labelShape : items = before ++ .label 9 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 ::
      ([movReg .di .cx,.label 20] ++ after) := by
    simpa [nativeGetTokenHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,errorFound,bound,_position,six,twelve⟩ :=
    assemble_label_literal_branch_prefix labelShape assembled
  exact ⟨target,stackError,found,errorFound,bound,by
    simpa [branchOpcode] using six,by
    simpa [branchOpcode] using twelve⟩

def NativeGetTokenGuardCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 9 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 6 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGetTokenGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGetTokenGuardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenGuardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGetToken_label9_guard_bytes]

theorem fullCompile_nativeGetTokenGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGetTokenGuardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGetTokenGuardCode_satisfies source) compiled

/-- The successful arm only needs the first nine bytes: CMP, JB, and the
    assembler-generated E9 +3 trampoline. -/
def NativeGetTokenGuardNormalCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 9 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8)

theorem assemble_nativeGetToken_label9_guard_normal_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 9 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
          (BitVec.ofNat 8) := by
  obtain ⟨target,stackError,found,_errorFound,bound,_six,twelve⟩ :=
    assemble_nativeGetToken_label9_guard_bytes built assembled
  refine ⟨target,found,bound,?_⟩
  have selected := congrArg (List.take 9) twelve
  simpa [List.take_take] using selected

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGetTokenGuardNormalCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGetTokenGuardNormalCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenGuardNormalCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGetToken_label9_guard_normal_bytes]

theorem fullCompile_nativeGetTokenGuardNormalCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeGetTokenGuardNormalCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGetTokenGuardNormalCode_satisfies source) compiled

private theorem architectureSteps_succ {n : Nat} {before middle after : State}
    (previous : ArchitectureCore.Steps n before middle)
    (last : ArchitectureCore.Step middle after) :
    ArchitectureCore.Steps (n+1) before after := by
  induction previous generalizing after with
  | zero state => simpa using ArchitectureCore.Steps.succ last (.zero _)
  | succ first rest ih =>
    exact .succ first (ih last)

private theorem nativeGetTokenGuardLoaded_of_code {image : Image}
    {machine : State} {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (guard : (image.code.drop (target-image.layout.codeStart)).take 4 =
      [0x3b,0x26,0xfc,0xff].map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeConsGuardLoaded image machine target := by
  have guard' : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    simpa using guard
  intro i byte selected
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) guard'
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded (target-image.layout.codeStart+i) byte same
  have address : image.layout.codeStart+
      (target-image.layout.codeStart+i) = target+i := by omega
  simpa [address] using memoryByte

/-- The actual raw182 CALL and patched raw86 jump are followed by the decoder's
first instruction at compiler-resolved label 9.  This theorem makes no choice
between stack-guard success and failure. -/
theorem fullCompile_getToken_native_label9_cmp {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve
      environment) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 3 machine
        (RuntimeCore.execute false nativeConsCmpInstruction 4
          (fullImageGetTokenPatchedAfter machine target)) := by
  obtain ⟨target,found,previous,_returnWord,_runtime,loaded,_patched⟩ :=
    fullCompile_getToken_native_entry compiled pre
  obtain ⟨codeTarget,codeFound,baseBound,guardCode⟩ :=
    fullCompile_nativeGetTokenGuardCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let landed := fullImageGetTokenPatchedAfter machine target
  have landedCode : CodeBytesLoaded image landed := by
    intro i byte selected
    simpa [landed,fullImageGetTokenPatchedAfter,nativeConsCmpInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,setIp] using loaded i byte selected
  have codeFour : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [0x3b,0x26,0xfc,0xff].map (BitVec.ofNat 8) := by
    have selected := congrArg (List.take 4) guardCode
    calc
      (image.code.drop (target-image.layout.codeStart)).take 4 =
          ((image.code.drop (target-image.layout.codeStart)).take 6).take 4 := by
            simp [List.take_take]
      _ = _ := by simpa using selected
  have guardLoaded : NativeConsGuardLoaded image landed target :=
    nativeGetTokenGuardLoaded_of_code baseBound codeFour landedCode
  have callCs : (getObjectTokenCall machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [getObjectTokenCall,SectorLisp.X86.execute,storeWord,setMemory,
      setReg,setIp] using pre.toFullImageCallPre.codeSegment
  have cs : landed.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [landed,fullImageGetTokenPatchedAfter,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp] using
        callCs
  have callIp : (getObjectTokenCall machine).ip = BitVec.ofNat 16 86 := by
    simp [getObjectTokenCall,SectorLisp.X86.execute,setReg,setIp,pre.entry]
  have ip : landed.ip = BitVec.ofNat 16 target := by
    exact resolvedRuntimePatch_execute_ip (getObjectTokenCall machine) 86 target
      (by decide) callIp
  have last : ArchitectureCore.Step landed
      (RuntimeCore.execute false nativeConsCmpInstruction 4 landed) :=
    nativeCons_label6_cmp_step guardLoaded cs ip
  refine ⟨target,found,?_⟩
  simpa [landed] using architectureSteps_succ previous last

/-- READ-specific resources which make the label-9 guard decision, rather
    than merely reaching its CMP.  The reserve is exact for the two-byte CALL
    prefix: 512 + 15906 - 2 = 16416. -/
structure FullImageGetTokenGuardPre (image : Image)
    (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop extends
    FullImageGetTokenCallerPre image semantic machine limit reserve
      environment where
  dataBytes : DataBytesLoaded image machine
  guardReserve : 15906 ≤ reserve

def fullImageGetTokenGuardAfterCmp (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsCmpInstruction 4
    (fullImageGetTokenPatchedAfter machine target)

def fullImageGetTokenGuardAfterBranch (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullImageGetTokenGuardAfterCmp machine target)

def fullImageGetTokenGuardAfterSkip (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullImageGetTokenGuardAfterBranch machine target)

/-- The compiler's installed bytes at DS:FFFC reconstruct 16416 in the
    post-CALL, post-patch state. -/
theorem fullImageGetTokenGuard_boundary_word {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (dataBytes : DataBytesLoaded image machine)
    (ds : machine.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := dataBytes 65532 (BitVec.ofNat 8 0x20) members.1
  have high := dataBytes 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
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
  rw [ds,segment,nextAddress,low,high]
  rfl

/-- The actual raw182 CALL, patched raw86 jump, label-9 CMP, untaken JB, and
    E9 +3 trampoline execute in order.  No carry premise is assumed: it is
    derived from the installed DS:FFFC word and the caller's reserve. -/
theorem fullCompile_getToken_native_label9_guard_normal {text : String}
    {image : Image} {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenGuardPre image semantic machine limit reserve
      environment) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 5 machine
        (fullImageGetTokenGuardAfterSkip machine target) ∧
      (fullImageGetTokenGuardAfterCmp machine target).flags.carry = false ∧
      (fullImageGetTokenGuardAfterSkip machine target).ip =
        BitVec.ofNat 16 (target+12) := by
  obtain ⟨target,found,entrySteps,_returnWord,_runtime,loaded,_patched⟩ :=
    fullCompile_getToken_native_entry compiled
      pre.toFullImageGetTokenCallerPre
  obtain ⟨codeTarget,codeFound,baseBound,codeNine⟩ :=
    fullCompile_nativeGetTokenGuardNormalCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let landed := fullImageGetTokenPatchedAfter machine target
  let afterCmp := fullImageGetTokenGuardAfterCmp machine target
  let afterBranch := fullImageGetTokenGuardAfterBranch machine target
  let afterSkip := fullImageGetTokenGuardAfterSkip machine target
  have landedCode : CodeBytesLoaded image landed := by
    intro i byte selected
    simpa [landed,fullImageGetTokenPatchedAfter,RuntimeCore.execute,setIp]
      using loaded i byte selected
  have codeSix : (image.code.drop
      (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
    have selected := congrArg (List.take 6) codeNine
    simpa [List.take_take] using selected
  have codeFour : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    have selected := congrArg (List.take 4) codeNine
    simpa [List.take_take] using selected
  have codeSkip : (image.code.drop
      ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00] := by
    have selected := congrArg (fun bytes => (bytes.drop 6).take 3) codeNine
    simpa [List.drop_take,List.take_take,List.drop_drop,Nat.add_comm]
      using selected
  have callCs : (getObjectTokenCall machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [getObjectTokenCall,SectorLisp.X86.execute,storeWord,setMemory,
      setReg,setIp] using
        pre.toFullImageGetTokenCallerPre.toFullImageCallPre.codeSegment
  have landedCs : landed.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [landed,fullImageGetTokenPatchedAfter,RuntimeCore.execute,setIp]
      using callCs
  have callIp : (getObjectTokenCall machine).ip = BitVec.ofNat 16 86 := by
    simp [getObjectTokenCall,SectorLisp.X86.execute,setReg,setIp,
      pre.toFullImageGetTokenCallerPre.entry]
  have landedIp : landed.ip = BitVec.ofNat 16 target :=
    resolvedRuntimePatch_execute_ip (getObjectTokenCall machine) 86 target
      (by decide) callIp
  have cmpStep : ArchitectureCore.Step landed afterCmp := by
    change ArchitectureCore.Step landed
      (RuntimeCore.execute false nativeConsCmpInstruction 4 landed)
    exact nativeCons_label6_cmp_step
      (nativeGetTokenGuardLoaded_of_code baseBound codeFour landedCode)
      landedCs landedIp
  have sp2Nat : (machine.regs .sp-2).toNat =
      (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 (by
      have lower :=
        pre.toFullImageGetTokenCallerPre.toFullImageCallPre.room.lower
      omega)
  have landedSp : landed.regs .sp = machine.regs .sp-2 := by
    simpa [landed,fullImageGetTokenPatchedAfter,RuntimeCore.execute,setIp]
      using (get_object_token_call_registers machine).1
  have stackFloor : 16416 ≤ (landed.regs .sp).toNat := by
    rw [landedSp,sp2Nat]
    have lower :=
      pre.toFullImageGetTokenCallerPre.toFullImageCallPre.room.lower
    have reserveLower := pre.guardReserve
    omega
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have ss : machine.segments .ss = BitVec.ofNat 16 0x7c0 := by
    simpa [addresses.dataSegment] using
      pre.toFullImageGetTokenCallerPre.toFullImageCallPre.stackSegment
  have upper : (machine.regs .sp-2).toNat+1 < 32768 := by
    rw [sp2Nat]
    have roomUpper :=
      pre.toFullImageGetTokenCallerPre.toFullImageCallPre.room.upper
    omega
  let callNext := setIp machine (machine.ip+3)
  let callBefore := setReg callNext .sp (machine.regs .sp-2)
  have dataBefore : DataBytesLoaded image callBefore := by
    simpa [DataBytesLoaded,callBefore,callNext,setReg,setIp] using pre.dataBytes
  have layout : FullImageDataStackWordLayout callBefore
      (machine.regs .sp-2) := by
    refine ⟨?_,?_,?_,upper⟩
    · simpa [callBefore,callNext,setReg,setIp,addresses.dataSegment] using
        pre.toFullImageGetTokenCallerPre.toFullImageCallPre.dataSegment
    · simpa [callBefore,callNext,setReg,setIp] using ss
    · rw [sp2Nat]
      have lower :=
        pre.toFullImageGetTokenCallerPre.toFullImageCallPre.room.lower
      have reserveLower := pre.guardReserve
      omega
  have dataStore := dataBefore.fullImage_stack_store compiled
    (value := callNext.ip) layout (by
    rw [sp2Nat]
    have lower :=
      pre.toFullImageGetTokenCallerPre.toFullImageCallPre.room.lower
    have reserveLower := pre.guardReserve
    omega)
  have dataCall : DataBytesLoaded image (getObjectTokenCall machine) := by
    simpa [DataBytesLoaded,getObjectTokenCall,SectorLisp.X86.execute,
      callBefore,callNext,setReg,setIp] using dataStore
  have dataLanded : DataBytesLoaded image landed := by
    simpa [DataBytesLoaded,landed,fullImageGetTokenPatchedAfter,
      RuntimeCore.execute,setIp] using dataCall
  have dsLanded : landed.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    simpa [landed,fullImageGetTokenPatchedAfter,getObjectTokenCall,
      SectorLisp.X86.execute,RuntimeCore.execute,storeWord,setMemory,setReg,setIp]
      using
        pre.toFullImageGetTokenCallerPre.toFullImageCallPre.dataSegment
  have boundary :=
    fullImageGetTokenGuard_boundary_word compiled dataLanded dsLanded
  have noCarry : afterCmp.flags.carry = false := by
    change decide ((landed.regs .sp).toNat <
      (loadWord landed .ds (BitVec.ofNat 16 0xfffc)).toNat) = false
    rw [boundary]
    simp [show ¬ (landed.regs .sp).toNat < 16416 by omega]
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    simp [afterCmp,fullImageGetTokenGuardAfterCmp,landed,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags,landedIp,
      BitVec.ofNat_add_ofNat]
  have landedBranchLoaded : NativeConsGuardBranchLoaded image landed target :=
    nativeConsGuardBranchLoaded_of_code baseBound codeSix landedCode
  have cmpMemory : afterCmp.memory = landed.memory := by
    simpa [afterCmp,fullImageGetTokenGuardAfterCmp] using
      nativeCons_cmp_memory landed
  have cmpSegments : afterCmp.segments = landed.segments := by
    simpa [afterCmp,fullImageGetTokenGuardAfterCmp] using
      nativeCons_cmp_segments landed
  have cmpBranchLoaded : NativeConsGuardBranchLoaded image afterCmp target := by
    intro i byte selected
    rw [cmpMemory]
    exact landedBranchLoaded i byte selected
  have branchStep : ArchitectureCore.Step afterCmp afterBranch := by
    change ArchitectureCore.Step afterCmp
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 afterCmp)
    exact nativeCons_label6_guardBranch_step
      cmpBranchLoaded (by rw [cmpSegments]; exact landedCs) ipCmp
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) := by
    exact nativeCons_guardBranch_ip_of_not_carry ipCmp noCarry
  have landedSkipLoaded : NativeConsGuardSkipLoaded image landed target :=
    nativeConsGuardSkipLoaded_of_code baseBound codeSkip landedCode
  have branchMemory : afterBranch.memory = afterCmp.memory := by
    simpa [afterBranch,fullImageGetTokenGuardAfterBranch] using
      nativeCons_guardBranch_memory afterCmp
  have branchSegments : afterBranch.segments = afterCmp.segments := by
    simpa [afterBranch,fullImageGetTokenGuardAfterBranch] using
      nativeCons_guardBranch_segments afterCmp
  have branchSkipLoaded : NativeConsGuardSkipLoaded image afterBranch target := by
    intro i byte selected
    rw [branchMemory,cmpMemory]
    exact landedSkipLoaded i byte selected
  have skipStep : ArchitectureCore.Step afterBranch afterSkip := by
    change ArchitectureCore.Step afterBranch
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 afterBranch)
    exact nativeCons_guardSkip_step
      branchSkipLoaded
      (by rw [branchSegments,cmpSegments]; exact landedCs) ipBranch
  have finalIp : afterSkip.ip = BitVec.ofNat 16 (target+12) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3
      afterBranch).ip = BitVec.ofNat 16 (target+12)
    simpa [Full.stackGuard,Asm.size] using nativeCons_guardSkip_ip ipBranch
  refine ⟨target,found,?_,noCarry,finalIp⟩
  have throughCmp : ArchitectureCore.Steps 3 machine afterCmp :=
    architectureSteps_succ entrySteps cmpStep
  have throughBranch : ArchitectureCore.Steps 4 machine afterBranch :=
    architectureSteps_succ throughCmp branchStep
  exact architectureSteps_succ throughBranch skipStep

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenHead
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_label9_guard_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGetTokenGuardCode
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_label9_cmp
#print axioms SlispCompiler.Correctness.fullCompile_nativeGetTokenGuardNormalCode
#print axioms SlispCompiler.Correctness.fullImageGetTokenGuard_boundary_word
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_label9_guard_normal
