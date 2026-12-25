import SlispCompiler.Correctness.FullImageGetTokenSourceCmpResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual normal source stack guard retains live original-resource state.
Aided by Muse Spark and Codex. -/
private theorem steps_succ {n : Nat} {before middle out : State}
    (steps : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Step middle out) :
    ArchitectureCore.Steps (n+1) before out := by
  induction steps generalizing out with
  | zero st => exact .succ last (.zero _)
  | succ first rest ih => exact .succ first (ih last)

/-- Actual JB preserves current resources in either architectural arm. -/
theorem FullImageExecutionPre.native_guard_branch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 before) limit reserve := by
  have regs := nativeCons_guardBranch_registers before
  exact pre.scratch_readonly (out := RuntimeCore.execute false nativeConsGuardBranchInstruction 2 before)
    compiled (nativeCons_guardBranch_memory before) (nativeCons_guardBranch_segments before)
    (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx)
    (congrArg Flags.direction (nativeCons_guardBranch_flags before))

/-- Actual E9 trampoline preserves current resources and all RAM. -/
theorem FullImageExecutionPre.native_guard_skip {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 before) limit reserve := by
  have regs := nativeCons_guardSkip_registers before
  have direction : (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 before).flags.direction = before.flags.direction := by
    simp only [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp]
  exact pre.scratch_readonly (out := RuntimeCore.execute false nativeConsGuardSkipInstruction 3 before)
    compiled (nativeCons_guardSkip_memory before) (nativeCons_guardSkip_segments before)
    (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction

private theorem source_cmp_ip (machine : State) (target : Nat) (entry : machine.ip = 182) :
    (fullImageGetTokenGuardAfterCmp machine target).ip = BitVec.ofNat 16 (target+4) := by
  have callIp : (getObjectTokenCall machine).ip = 86 := by
    simp [getObjectTokenCall,SectorLisp.X86.execute,setReg,setIp,entry]
  have landedIp : (fullImageGetTokenPatchedAfter machine target).ip = BitVec.ofNat 16 target :=
    resolvedRuntimePatch_execute_ip (getObjectTokenCall machine) 86 target (by decide) callIp
  change (fullImageGetTokenPatchedAfter machine target).ip + 4 = _
  rw [landedIp]
  simpa using BitVec.ofNat_add_ofNat target 4

/-- CALL182, patch86, native CMP/JB/E9 form the actual normal five-step
source prefix. Full resources and the original RAM queue share the SAME
endpoint, charging only CALL2. Safe is the live SP/boundary comparison; no
whole initial data snapshot or assumed normal execution is supplied. -/
theorem fullCompile_getToken_source_guard_resources {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 5 machine (fullImageGetTokenGuardAfterSkip machine target) ∧
      FullImageExecutionPre image semantic (fullImageGetTokenGuardAfterSkip machine target) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageGetTokenGuardAfterSkip machine target) world cursor ∧
      (fullImageGetTokenGuardAfterSkip machine target).ip = BitVec.ofNat 16 (target+12) ∧
      (fullImageGetTokenGuardAfterSkip machine target).memory = (fullImageGetTokenGuardAfterCmp machine target).memory ∧
      (fullImageGetTokenGuardAfterSkip machine target).regs = (fullImageGetTokenGuardAfterCmp machine target).regs := by
  obtain ⟨target,found,previous,cmpPre,cmpKeyboard,noCarry⟩ := fullCompile_getToken_source_cmp_resources compiled pre keyboard safe
  obtain ⟨actual,actualFound,base,codeNine⟩ := fullCompile_nativeGetTokenGuardNormalCode compiled
  have same : actual = target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  let afterCmp := fullImageGetTokenGuardAfterCmp machine target
  let afterBranch := fullImageGetTokenGuardAfterBranch machine target
  let afterSkip := fullImageGetTokenGuardAfterSkip machine target
  have codeSix : (image.code.drop (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
    have selected := congrArg (List.take 6) codeNine
    simpa [List.take_take] using selected
  have codeSkip : (image.code.drop ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,BitVec.ofNat 8 0x00] := by
    have selected := congrArg (fun bytes => (bytes.drop 6).take 3) codeNine
    simpa [List.drop_take,List.take_take,List.drop_drop,Nat.add_comm] using selected
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := source_cmp_ip machine target pre.entry
  have branchLoaded : NativeConsGuardBranchLoaded image afterCmp target :=
    nativeConsGuardBranchLoaded_of_code base codeSix cmpPre.nativeCode
  have branchStep : ArchitectureCore.Step afterCmp afterBranch :=
    nativeCons_label6_guardBranch_step (machine := afterCmp) (target := target) branchLoaded cmpPre.codeSegment ipCmp
  have branchPre : FullImageExecutionPre image semantic afterBranch limit (reserve-2) :=
    cmpPre.native_guard_branch (before := afterCmp) compiled
  have branchKeyboard := cmpKeyboard.memory_frame (out := afterBranch) (nativeCons_guardBranch_memory afterCmp)
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) := nativeCons_guardBranch_ip_of_not_carry ipCmp noCarry
  have skipLoaded : NativeConsGuardSkipLoaded image afterBranch target :=
    nativeConsGuardSkipLoaded_of_code base codeSkip branchPre.nativeCode
  have skipStep : ArchitectureCore.Step afterBranch afterSkip :=
    nativeCons_guardSkip_step (machine := afterBranch) (target := target) skipLoaded branchPre.codeSegment ipBranch
  have finalPre : FullImageExecutionPre image semantic afterSkip limit (reserve-2) :=
    branchPre.native_guard_skip (before := afterBranch) compiled
  have finalKeyboard := branchKeyboard.memory_frame (out := afterSkip) (nativeCons_guardSkip_memory afterBranch)
  have finalIp : afterSkip.ip = BitVec.ofNat 16 (target+12) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 afterBranch).ip = BitVec.ofNat 16 (target+12)
    simpa [Full.stackGuard,Asm.size] using nativeCons_guardSkip_ip ipBranch
  exact ⟨target,found,steps_succ (steps_succ previous branchStep) skipStep,finalPre,finalKeyboard,finalIp,
    (nativeCons_guardSkip_memory afterBranch).trans (nativeCons_guardBranch_memory afterCmp),
    (nativeCons_guardSkip_registers afterBranch).trans (nativeCons_guardBranch_registers afterCmp)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.native_guard_branch
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.native_guard_skip
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_guard_resources
