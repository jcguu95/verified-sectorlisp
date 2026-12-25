import SlispCompiler.Correctness.FullImageReadGuardBytes
import SlispCompiler.Correctness.FullImageInternGuardBytes
import SlispCompiler.Correctness.FullImageGetTokenSourceGuardResources
import SlispCompiler.Correctness.FullImageLiteralReturnSteps
import SlispCompiler.Correctness.FullImageReadNativeEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Live native READ/Intern guards, aided by Muse Spark and Codex. -/
def fullImageReaderGuardCompared (before : State) : State := RuntimeCore.execute false nativeConsCmpInstruction 4 before
def fullImageReaderGuardBranched (before : State) : State := RuntimeCore.execute false nativeConsGuardBranchInstruction 2 (fullImageReaderGuardCompared before)
def fullImageReaderGuardReady (before : State) : State := RuntimeCore.execute false nativeConsGuardSkipInstruction 3 (fullImageReaderGuardBranched before)

/-- Actual current-memory CMP/JB/E9 guard. The normal arm follows from live
SP/DS:FFFC alone; it retains all registers, RAM, caller words and resources. -/
theorem fullCompile_reader_guard_live {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (base : image.layout.codeStart≤target)
    (whole : (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (entry : before.ip=BitVec.ofNat 16 target)
    (safe : (loadWord before .ds 0xfffc).toNat≤(before.regs .sp).toNat) :
    RuntimeCore.Steps 3 before (fullImageReaderGuardReady before) ∧
    SectorLisp.X86.BiosExecution 3 before (fullImageReaderGuardReady before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReaderGuardReady before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReaderGuardReady before) world cursor ∧
    (fullImageReaderGuardReady before).ip=BitVec.ofNat 16 (target+12) ∧
    (fullImageReaderGuardReady before).memory=before.memory ∧
    (fullImageReaderGuardReady before).segments=before.segments ∧
    (fullImageReaderGuardReady before).regs=before.regs ∧
    (∀ offset : Word, loadWord (fullImageReaderGuardReady before) .ss offset=loadWord before .ss offset) := by
  have cmpWindow := congrArg (List.take 4) whole
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 2) whole
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) whole
  let compared := fullImageReaderGuardCompared before
  let branched := fullImageReaderGuardBranched before
  let out := fullImageReaderGuardReady before
  have cmp : RuntimeCore.Step before compared :=
    fullImage_literal_four_runtime_step (before := before) (target := target) (instruction := nativeConsCmpInstruction)
      (b0 := 0x3b) (b1 := 0x26) (b2 := 0xfc) (b3 := 0xff) base
      (by simpa [List.take_take] using cmpWindow) pre.nativeCode pre.codeSegment entry
      (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have cmpPre := pre.native_stack_cmp compiled
  have cmpIp : compared.ip=BitVec.ofNat 16 (target+4) := by change before.ip+4=_;rw [entry];exact BitVec.ofNat_add_ofNat target 4
  have noCarry : compared.flags.carry=false := by
    change decide ((before.regs .sp).toNat < (loadWord before .ds 0xfffc).toNat)=false
    exact decide_eq_false (by omega)
  have branchRelative : target+4-image.layout.codeStart=target-image.layout.codeStart+4 := by omega
  have branch : RuntimeCore.Step compared branched :=
    fullImage_literal_two_runtime_step (before := compared) (target := target+4) (instruction := nativeConsGuardBranchInstruction)
      (b0 := 0x72) (b1 := 3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,branchRelative] using branchWindow)
      cmpPre.nativeCode cmpPre.codeSegment cmpIp (by decide) (by decide) (by intro tail;rfl)
  have branchPre := cmpPre.native_guard_branch compiled
  have branchIp : branched.ip=BitVec.ofNat 16 (target+6) := by
    change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 compared).ip=_
    exact nativeCons_guardBranch_ip_of_not_carry cmpIp noCarry
  have skipRelative : target+6-image.layout.codeStart=target-image.layout.codeStart+6 := by omega
  have skip : RuntimeCore.Step branched out :=
    fullImage_literal_three_runtime_step (before := branched) (target := target+6) (instruction := nativeConsGuardSkipInstruction)
      (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative] using skipWindow)
      branchPre.nativeCode branchPre.codeSegment branchIp (by decide) (by decide) (by decide) (by intro tail;rfl)
  have outPre := branchPre.native_guard_skip compiled
  have memory : out.memory=before.memory :=
    (nativeCons_guardSkip_memory branched).trans ((nativeCons_guardBranch_memory compared).trans (nativeCons_cmp_memory before))
  have segments : out.segments=before.segments :=
    (nativeCons_guardSkip_segments branched).trans ((nativeCons_guardBranch_segments compared).trans (nativeCons_cmp_segments before))
  have regs : out.regs=before.regs :=
    (nativeCons_guardSkip_registers branched).trans ((nativeCons_guardBranch_registers compared).trans (nativeCons_cmp_registers before))
  have ip : out.ip=BitVec.ofNat 16 (target+12) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 branched).ip=_
    simpa [Full.stackGuard,Asm.size] using nativeCons_guardSkip_ip (machine := branched) (target := target) branchIp
  have run : RuntimeCore.Steps 3 before out := .succ cmp (.succ branch (.succ skip (.zero _)))
  exact ⟨run,bios_execution_base_steps run world,outPre,keyboard.memory_frame memory,ip,memory,segments,regs,
    by intro offset;change read16 out.memory (physical (out.segments .ss) offset)=_;rw [memory,segments];rfl⟩

/-- Successful full compilation supplies every actual guard byte for either
native source continuation. No fresh whole-image data/code load is supplied. -/
theorem fullCompile_reader_guard_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels (if token=[40] then 8 else 12) = .ok target)
    (entry : before.ip=BitVec.ofNat 16 target)
    (safe : (loadWord before .ds 0xfffc).toNat≤(before.regs .sp).toNat) :
    SectorLisp.X86.BiosExecution 3 before (fullImageReaderGuardReady before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReaderGuardReady before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReaderGuardReady before) world cursor ∧
    (fullImageReaderGuardReady before).ip=BitVec.ofNat 16 (target+12) ∧
    (fullImageReaderGuardReady before).memory=before.memory ∧
    (fullImageReaderGuardReady before).segments=before.segments ∧
    (fullImageReaderGuardReady before).regs=before.regs ∧
    (∀ offset : Word, loadWord (fullImageReaderGuardReady before) .ss offset=loadWord before .ss offset) := by
  have bytes : ∃ actual, lookupLabel image.labels (if token=[40] then 8 else 12)=.ok actual ∧
      image.layout.codeStart≤actual ∧ (image.code.drop (actual-image.layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
    by_cases opening : token=[40]
    · simpa only [NativeReadGuardNormalCodeProvenance,ite_eq_left opening] using fullCompile_nativeReadGuardCode compiled
    · simpa only [NativeInternGuardNormalCodeProvenance,ite_eq_right opening] using fullCompile_nativeInternGuardCode compiled
  obtain ⟨actual,actualFound,base,whole⟩ := bytes
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  exact (fullCompile_reader_guard_live compiled pre keyboard base whole entry safe).2
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_guard_live
#print axioms SlispCompiler.Correctness.fullCompile_reader_guard_entry
