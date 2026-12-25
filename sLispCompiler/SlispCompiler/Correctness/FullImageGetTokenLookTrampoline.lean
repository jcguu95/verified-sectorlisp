import SlispCompiler.Correctness.FullImageLiteralSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual JBE/E9 native scanner trampoline, with original live resources.
Aided by Muse Spark and Codex. -/
def nativeGetTokenLookJbe : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .belowOrEqual 3)))
def nativeGetTokenLookAfterJbe (before : State) : State :=
  RuntimeCore.execute false nativeGetTokenLookJbe 2 before

private theorem jbe_frame (before : State) :
    (nativeGetTokenLookAfterJbe before).memory = before.memory ∧
    (nativeGetTokenLookAfterJbe before).segments = before.segments ∧
    (nativeGetTokenLookAfterJbe before).regs = before.regs ∧
    (nativeGetTokenLookAfterJbe before).flags = before.flags := by
  by_cases taken : conditionHolds before.flags .belowOrEqual = true <;>
    simp [nativeGetTokenLookAfterJbe,nativeGetTokenLookJbe,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,taken]

private theorem readonly_pre {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (frame : out.memory = before.memory ∧ out.segments = before.segments ∧
      out.regs = before.regs ∧ out.flags = before.flags) :
    FullImageExecutionPre image semantic out limit reserve := by
  exact pre.scratch_readonly compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp)
    (congrFun frame.2.2.1 .sp) (congrFun frame.2.2.1 .bx) (congrArg Flags.direction frame.2.2.2)

/-- A complete emitted trampoline fits the actual successful compile range. -/
theorem fullCompile_getToken_look_bound {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (found : lookupLabel image.labels 20 = .ok target) : target+12 ≤ 65536 := by
  obtain ⟨actual,next,actualFound,_,base,_,whole⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have length := congrArg List.length whole
  simp only [List.length_take,List.length_drop,List.length_map] at length
  have literalLength : ([0x88,0xd0,0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+12)).length = 12 := by
    simp [relativeBytes,wordBytes]
  rw [literalLength] at length
  have bound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  omega

/-- Actual arbitrary emitted E9, using the already proved relative decoder. -/
theorem fullImage_native_relative_jump_step {image : Image} {before : State} {site target : Nat}
    (base : image.layout.codeStart ≤ site)
    (window : (image.code.drop (site-image.layout.codeStart)).take 3 =
      ([0xe9] ++ relativeBytes target (site+3)).map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 site) :
    ArchitectureCore.Step before (RuntimeCore.execute false
      (.jumpRelative (BitVec.ofNat 16 (target+65536-(site+3)))) 3 before) := by
  apply fullImage_literal_three_step (b0 := 0xe9)
    (b1 := (target+65536-(site+3))%256)
    (b2 := (target+65536-(site+3))%65536/256%256)
    base (by simpa [relativeBytes,wordBytes] using window) code cs entry
    (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  intro tail
  simpa [relativeBytes,wordBytes] using resolvedRuntimePatch_prefix_decode site target tail

/-- Both real JBE arms execute their actual E9, reaching label21 for a space
or label20+12 for a token byte. RAM, registers, flags, queue and full resources
share the same two-step endpoint; no successful-history oracle is supplied. -/
theorem fullCompile_getToken_look_trampoline {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+4)) :
    ∃ next out, lookupLabel image.labels 21 = .ok next ∧
      ArchitectureCore.Steps 2 before out ∧
      FullImageExecutionPre image semantic out limit reserve ∧
      FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if conditionHolds before.flags .belowOrEqual then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+12)) ∧
      out.memory = before.memory ∧ out.segments = before.segments ∧
      out.regs = before.regs ∧ out.flags = before.flags := by
  obtain ⟨actual,next,actualFound,nextFound,base,_,whole⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 2) whole
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) whole
  have jumpWindow := congrArg (fun bytes : List Byte => (bytes.drop 9).take 3) whole
  have branchRelative : target+4-image.layout.codeStart = target-image.layout.codeStart+4 := by omega
  have skipRelative : target+6-image.layout.codeStart = target-image.layout.codeStart+6 := by omega
  have jumpRelative : target+9-image.layout.codeStart = target-image.layout.codeStart+9 := by omega
  let branch := nativeGetTokenLookAfterJbe before
  have first : ArchitectureCore.Step before branch :=
    fullImage_literal_two_step (b0 := 0x76) (b1 := 3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,branchRelative,List.map_append,relativeBytes,wordBytes] using branchWindow)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;rfl)
  have frame := jbe_frame before
  have branchPre : FullImageExecutionPre image semantic branch limit reserve := readonly_pre compiled pre frame
  have branchKeyboard := keyboard.memory_frame (out := branch) frame.1
  by_cases taken : conditionHolds before.flags .belowOrEqual = true
  · have ip : branch.ip = BitVec.ofNat 16 (target+9) := by
      simp [branch,nativeGetTokenLookAfterJbe,nativeGetTokenLookJbe,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,taken,entry,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    let out := RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 (next+65536-(target+12)))) 3 branch
    have second : ArchitectureCore.Step branch out :=
      fullImage_native_relative_jump_step (site := target+9) (target := next) (by omega)
        (by simpa [List.drop_take,List.take_take,List.drop_drop,jumpRelative,List.map_append,relativeBytes,wordBytes,Nat.add_assoc] using jumpWindow)
        branchPre.nativeCode branchPre.codeSegment ip
    have jumpFrame : out.memory = branch.memory ∧ out.segments = branch.segments ∧ out.regs = branch.regs ∧ out.flags = branch.flags := ⟨rfl,rfl,rfl,rfl⟩
    have finalPre := readonly_pre compiled branchPre jumpFrame
    have finalKeyboard := branchKeyboard.memory_frame (out := out) jumpFrame.1
    have finalIp : out.ip = BitVec.ofNat 16 next := by
      simpa [out,Nat.add_assoc] using resolvedRuntimePatch_execute_ip branch (target+9) next
        (by have bound := fullCompile_getToken_look_bound compiled found;omega) ip
    refine ⟨next,out,nextFound,.succ first (.succ second (.zero _)),finalPre,finalKeyboard,?_,
      jumpFrame.1.trans frame.1,jumpFrame.2.1.trans frame.2.1,
      jumpFrame.2.2.1.trans frame.2.2.1,jumpFrame.2.2.2.trans frame.2.2.2⟩
    simpa only [taken,ite_true] using finalIp
  · have ip : branch.ip = BitVec.ofNat 16 (target+6) := by
      simp [branch,nativeGetTokenLookAfterJbe,nativeGetTokenLookJbe,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,taken,entry,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    let out := RuntimeCore.execute false (.jumpRelative 3) 3 branch
    have second : ArchitectureCore.Step branch out :=
      fullImage_literal_three_step (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
        (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative,List.map_append,relativeBytes,wordBytes] using skipWindow)
        branchPre.nativeCode branchPre.codeSegment ip (by decide) (by decide) (by decide) (by intro tail;rfl)
    have jumpFrame : out.memory = branch.memory ∧ out.segments = branch.segments ∧ out.regs = branch.regs ∧ out.flags = branch.flags := ⟨rfl,rfl,rfl,rfl⟩
    have finalPre := readonly_pre compiled branchPre jumpFrame
    have finalKeyboard := branchKeyboard.memory_frame (out := out) jumpFrame.1
    have finalIp : out.ip = BitVec.ofNat 16 (target+12) := by
      simp [out,RuntimeCore.execute,setIp,ip,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    refine ⟨next,out,nextFound,.succ first (.succ second (.zero _)),finalPre,finalKeyboard,?_,
      jumpFrame.1.trans frame.1,jumpFrame.2.1.trans frame.2.1,
      jumpFrame.2.2.1.trans frame.2.2.1,jumpFrame.2.2.2.trans frame.2.2.2⟩
    simpa [taken] using finalIp
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_bound
#print axioms SlispCompiler.Correctness.fullImage_native_relative_jump_step
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_trampoline
