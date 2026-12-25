import SlispCompiler.Correctness.FullImageReaderConsGuardBytes
import SlispCompiler.Correctness.FullImageInternGuardBytes
import SlispCompiler.Correctness.FullImageGetTokenSourceGuardResources
import SlispCompiler.Correctness.FullImageLiteralReturnSteps
import SlispCompiler.Correctness.FullImageReadNativeEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual native6 heap guard, including equality at the boundary. Aided by Muse Spark and Codex. -/
def fullImageReaderConsHeapGuardCompared (before : State) : State := RuntimeCore.execute false nativeConsHeapCmpInstruction 4 before
def fullImageReaderConsHeapGuardBranched (before : State) : State := RuntimeCore.execute false nativeConsHeapBranchInstruction 2 (fullImageReaderConsHeapGuardCompared before)
def fullImageReaderConsHeapGuardReady (before : State) : State := RuntimeCore.execute false nativeConsGuardSkipInstruction 3 (fullImageReaderConsHeapGuardBranched before)

/-- Actual CMP CX,DS:FFFE / JA / E9 normal guard from original live resources.
Both strictly below and equal boundary cases execute; no future guard premise. -/
theorem fullCompile_reader_cons_heap_guard_live {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (base : image.layout.codeStart≤target)
    (whole : (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (entry : before.ip=BitVec.ofNat 16 target)
    (safe : (before.regs .cx).toNat≤(loadWord before .ds 0xfffe).toNat) :
    RuntimeCore.Steps 3 before (fullImageReaderConsHeapGuardReady before) ∧
    SectorLisp.X86.BiosExecution 3 before (fullImageReaderConsHeapGuardReady before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReaderConsHeapGuardReady before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReaderConsHeapGuardReady before) world cursor ∧
    (fullImageReaderConsHeapGuardReady before).ip=BitVec.ofNat 16 (target+12) ∧
    (fullImageReaderConsHeapGuardReady before).memory=before.memory ∧
    (fullImageReaderConsHeapGuardReady before).segments=before.segments ∧
    (fullImageReaderConsHeapGuardReady before).regs=before.regs ∧
    (∀ offset : Word, loadWord (fullImageReaderConsHeapGuardReady before) .ss offset=loadWord before .ss offset) := by
  have cmpWindow := congrArg (List.take 4) whole
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 2) whole
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) whole
  let compared := fullImageReaderConsHeapGuardCompared before
  let branched := fullImageReaderConsHeapGuardBranched before
  let out := fullImageReaderConsHeapGuardReady before
  have cmp : RuntimeCore.Step before compared :=
    fullImage_literal_four_runtime_step (before := before) (target := target) (instruction := nativeConsHeapCmpInstruction)
      (b0 := 0x3b) (b1 := 0x0e) (b2 := 0xfe) (b3 := 0xff) base
      (by simpa [List.take_take] using cmpWindow) pre.nativeCode pre.codeSegment entry
      (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have cmpRegs := nativeCons_heapCmp_registers before
  have cmpPre := pre.scratch_readonly (out := compared) compiled (nativeCons_heapCmp_memory before)
    (nativeCons_heapCmp_segments before) (congrFun cmpRegs .cx) (congrFun cmpRegs .bp)
    (congrFun cmpRegs .sp) (congrFun cmpRegs .bx) (by rfl)
  have cmpIp : compared.ip=BitVec.ofNat 16 (target+4) := by change before.ip+4=_;rw [entry];exact BitVec.ofNat_add_ofNat target 4
  have notAbove : (!(compared.flags.carry || compared.flags.zero) : Bool)=false := by
    by_cases smaller : (before.regs .cx).toNat<(loadWord before .ds 0xfffe).toNat
    · have carry : compared.flags.carry=true := (nativeCons_heapCmp_carry before).mpr smaller
      simp only [carry,Bool.true_or,Bool.not_true]
    · have equal : before.regs .cx=loadWord before .ds 0xfffe := by
        apply BitVec.eq_of_toNat_eq
        omega
      have zero : compared.flags.zero=true := by
        change ((before.regs .cx-loadWord before .ds 0xfffe)==0)=true
        rw [equal,BitVec.sub_self]
        rfl
      simp only [zero,Bool.or_true,Bool.not_true]
  have branchRelative : target+4-image.layout.codeStart=target-image.layout.codeStart+4 := by omega
  have branch : RuntimeCore.Step compared branched :=
    fullImage_literal_two_runtime_step (before := compared) (target := target+4) (instruction := nativeConsHeapBranchInstruction)
      (b0 := 0x77) (b1 := 3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,branchRelative] using branchWindow)
      cmpPre.nativeCode cmpPre.codeSegment cmpIp (by decide) (by decide) (by intro tail;rfl)
  have branchRegs := nativeCons_heapBranch_registers compared
  have branchDirection : branched.flags.direction=compared.flags.direction := by
    simp only [branched,fullImageReaderConsHeapGuardBranched,nativeConsHeapBranchInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    split <;> rfl
  have branchPre := cmpPre.scratch_readonly (out := branched) compiled (nativeCons_heapBranch_memory compared)
    (nativeCons_heapBranch_segments compared) (congrFun branchRegs .cx) (congrFun branchRegs .bp)
    (congrFun branchRegs .sp) (congrFun branchRegs .bx) branchDirection
  have branchIp : branched.ip=BitVec.ofNat 16 (target+6) := by
    change (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 compared).ip=_
    rw [nativeCons_heapBranch_ip,notAbove]
    simp only [Bool.false_eq_true,ite_false,cmpIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+4) 2
  have skipRelative : target+6-image.layout.codeStart=target-image.layout.codeStart+6 := by omega
  have skip : RuntimeCore.Step branched out :=
    fullImage_literal_three_runtime_step (before := branched) (target := target+6) (instruction := nativeConsGuardSkipInstruction)
      (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative] using skipWindow)
      branchPre.nativeCode branchPre.codeSegment branchIp (by decide) (by decide) (by decide) (by intro tail;rfl)
  have outPre := branchPre.native_guard_skip compiled
  have memory : out.memory=before.memory :=
    (nativeCons_guardSkip_memory branched).trans ((nativeCons_heapBranch_memory compared).trans (nativeCons_heapCmp_memory before))
  have segments : out.segments=before.segments :=
    (nativeCons_guardSkip_segments branched).trans ((nativeCons_heapBranch_segments compared).trans (nativeCons_heapCmp_segments before))
  have regs : out.regs=before.regs :=
    (nativeCons_guardSkip_registers branched).trans ((nativeCons_heapBranch_registers compared).trans (nativeCons_heapCmp_registers before))
  have ip : out.ip=BitVec.ofNat 16 (target+12) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 branched).ip=_
    simpa [Full.stackGuard,Asm.size] using nativeCons_guardSkip_ip (machine := branched) (target := target) branchIp
  have run : RuntimeCore.Steps 3 before out := .succ cmp (.succ branch (.succ skip (.zero _)))
  exact ⟨run,bios_execution_base_steps run world,outPre,keyboard.memory_frame memory,ip,memory,segments,regs,
    by intro offset;change read16 out.memory (physical (out.segments .ss) offset)=_;rw [memory,segments];rfl⟩


def fullImageReaderConsGuardsReady (before : State) : State :=
  fullImageReaderConsHeapGuardReady (fullImageReaderGuardReady before)

theorem fullCompile_reader_cons_guards {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word} (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.ip=BitVec.ofNat 16 target)
    (stackSafe : (loadWord before .ds 0xfffc).toNat≤(before.regs .sp).toNat)
    (heapSafe : (before.regs .cx).toNat≤(loadWord before .ds 0xfffe).toNat) :
    SectorLisp.X86.BiosExecution 6 before (fullImageReaderConsGuardsReady before) world world [] ∧
      FullImageExecutionPre image semantic (fullImageReaderConsGuardsReady before) limit reserve ∧
      FullImageKeyboardEnvironment (fullImageReaderConsGuardsReady before) world cursor ∧
      (fullImageReaderConsGuardsReady before).ip=BitVec.ofNat 16 (target+24) ∧
      (fullImageReaderConsGuardsReady before).memory=before.memory ∧
      (fullImageReaderConsGuardsReady before).segments=before.segments ∧
      (fullImageReaderConsGuardsReady before).regs=before.regs ∧
      (∀ offset : Word,loadWord (fullImageReaderConsGuardsReady before) .ss offset=loadWord before .ss offset) := by
  obtain ⟨base,bytes⟩ := fullCompile_reader_cons_stack_guard_bytes compiled found
  obtain ⟨_,stack,stackPre,stackKeyboard,stackIp,stackMemory,stackSegments,stackRegs,_⟩ :=
    fullCompile_reader_guard_live compiled pre keyboard base bytes entry stackSafe
  obtain ⟨heapBase,heapBytes⟩ := fullCompile_reader_cons_heap_guard_bytes compiled found
  have safe : ((fullImageReaderGuardReady before).regs .cx).toNat≤
      (loadWord (fullImageReaderGuardReady before) .ds 0xfffe).toNat := by
    simpa only [loadWord,stackRegs,stackMemory,stackSegments] using heapSafe
  obtain ⟨_,heap,heapPre,heapKeyboard,heapIp,heapMemory,heapSegments,heapRegs,_⟩ :=
    fullCompile_reader_cons_heap_guard_live compiled stackPre stackKeyboard heapBase heapBytes stackIp safe
  have memory : (fullImageReaderConsGuardsReady before).memory=before.memory := heapMemory.trans stackMemory
  have segments : (fullImageReaderConsGuardsReady before).segments=before.segments := heapSegments.trans stackSegments
  exact ⟨bios_execution_append stack heap,heapPre,heapKeyboard,
    by simpa only [fullImageReaderConsGuardsReady,Nat.add_assoc] using heapIp,memory,segments,heapRegs.trans stackRegs,
    by intro offset;change read16 (fullImageReaderConsGuardsReady before).memory (physical ((fullImageReaderConsGuardsReady before).segments .ss) offset)=_;rw [memory,segments];rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_heap_guard_live
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_guards
