import SlispCompiler.Correctness.FullImageGetTokenSourceEntryBios
import SlispCompiler.Correctness.FullImageLiteralReturnSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real original READ normal stack guard BIOS prefix.
Aided by Muse Spark and Codex. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)

/-- Live initial SP/DS:FFFC derives the actual normal CMP/JB/E9 execution;
CALL/patch plus guard are a five-step BIOS trace retaining all original
resources/queue with the genuine two-byte CALL charge. -/
theorem fullCompile_getToken_source_guard_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      RuntimeCore.Steps 5 machine (fullImageGetTokenGuardAfterSkip machine target) ∧
      SectorLisp.X86.BiosExecution 5 machine (fullImageGetTokenGuardAfterSkip machine target) world world [] ∧
      FullImageExecutionPre image semantic (fullImageGetTokenGuardAfterSkip machine target) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageGetTokenGuardAfterSkip machine target) world cursor ∧
      (fullImageGetTokenGuardAfterSkip machine target).ip = BitVec.ofNat 16 (target+12) := by
  obtain ⟨target,found,initialRun,_,landedPre,_,_,landedIp,_⟩ := fullCompile_getToken_source_entry_bios compiled pre keyboard
  obtain ⟨actual,actualFound,_,cmpPre,_,noCarry⟩ := fullCompile_getToken_source_cmp_resources compiled pre keyboard safe
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨actual,actualFound,_,outPre,outQueue,outIp,_,_⟩ := fullCompile_getToken_source_guard_resources compiled pre keyboard safe
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨actual,actualFound,base,whole⟩ := fullCompile_nativeGetTokenGuardNormalCode compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have cmpWindow := congrArg (List.take 4) whole
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 2) whole
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) whole
  have branchRelative : target+4-image.layout.codeStart = target-image.layout.codeStart+4 := by omega
  have skipRelative : target+6-image.layout.codeStart = target-image.layout.codeStart+6 := by omega
  let landed := fullImageGetTokenPatchedAfter machine target
  let compared := fullImageGetTokenGuardAfterCmp machine target
  let branched := fullImageGetTokenGuardAfterBranch machine target
  let out := fullImageGetTokenGuardAfterSkip machine target
  have cmp : RuntimeCore.Step landed compared :=
    fullImage_literal_four_runtime_step (before := landed) (target := target) (instruction := nativeConsCmpInstruction)
      (b0 := 0x3b) (b1 := 0x26) (b2 := 0xfc) (b3 := 0xff) base
      (by simpa [List.take_take] using cmpWindow) landedPre.nativeCode landedPre.codeSegment landedIp
      (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have cmpIp : compared.ip = BitVec.ofNat 16 (target+4) := by
    change landed.ip+4 = _;rw [landedIp];exact BitVec.ofNat_add_ofNat target 4
  have branch : RuntimeCore.Step compared branched :=
    fullImage_literal_two_runtime_step (before := compared) (target := target+4) (instruction := nativeConsGuardBranchInstruction) (b0 := 0x72) (b1 := 3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,branchRelative] using branchWindow)
      cmpPre.nativeCode cmpPre.codeSegment cmpIp (by decide) (by decide) (by intro tail;rfl)
  have branchPre : FullImageExecutionPre image semantic branched limit (reserve-2) := cmpPre.native_guard_branch compiled
  have branchIp : branched.ip = BitVec.ofNat 16 (target+6) := nativeCons_guardBranch_ip_of_not_carry cmpIp noCarry
  have decodeSkip : ∀ tail : List Nat, ArchitectureCore.decode ([0xe9,3,0]++tail) = some (.base nativeConsGuardSkipInstruction,3) := by intro tail;rfl
  have skip : RuntimeCore.Step branched out :=
    fullImage_literal_three_runtime_step (before := branched) (target := target+6) (instruction := nativeConsGuardSkipInstruction) (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative] using skipWindow)
      branchPre.nativeCode branchPre.codeSegment branchIp (by decide) (by decide) (by decide) decodeSkip
  have run : RuntimeCore.Steps 5 machine out := runtime_append initialRun (.succ cmp (.succ branch (.succ skip (.zero _))))
  exact ⟨target,found,run,bios_execution_base_steps run world,outPre,outQueue,outIp⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_guard_bios
