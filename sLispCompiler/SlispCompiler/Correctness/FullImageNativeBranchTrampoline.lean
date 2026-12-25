import SlispCompiler.Correctness.FullImageGetTokenDelimiterBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual generic assembler conditional trampoline, with true BIOS CPU steps.
Aided by Muse Spark and Codex. -/
def nativeBranchState (condition : Condition) (before : State) : State :=
  RuntimeCore.execute false (.base (.base (.core (.branch condition 3)))) 2 before
private theorem branch_frame (condition : Condition) (before : State) :
    (nativeBranchState condition before).memory = before.memory ∧
    (nativeBranchState condition before).segments = before.segments ∧
    (nativeBranchState condition before).regs = before.regs ∧
    (nativeBranchState condition before).flags = before.flags := by
  by_cases taken : conditionHolds before.flags condition = true <;>
    simp [nativeBranchState,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,taken]
private theorem readonly_pre {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (frame : out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs ∧ out.flags = before.flags) :
    FullImageExecutionPre image semantic out limit reserve := by
  exact pre.scratch_readonly compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp) (congrFun frame.2.2.1 .sp)
    (congrFun frame.2.2.1 .bx) (congrArg Flags.direction frame.2.2.2)
/-- Both actual branch/E9 paths execute in two CPU steps, with the SAME pure
BIOS/resource/queue/machine endpoint. The supplied window is emitted code;
the decoder premise merely specifies the selected short-branch opcode. -/
theorem fullImage_native_branch_trampoline {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve site next opcode : Nat}
    {world : BiosWorld} {cursor : Word} {condition : Condition}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (base : image.layout.codeStart ≤ site) (bound : site+8 ≤ 65536)
    (window : (image.code.drop (site-image.layout.codeStart)).take 8 =
      ([opcode,3,0xe9,3,0,0xe9] ++ relativeBytes next (site+8)).map (BitVec.ofNat 8))
    (entry : before.ip = BitVec.ofNat 16 site) (opcodeSmall : opcode < 256)
    (recognized : ∀ tail : List Nat, ArchitectureCore.decode ([opcode,3]++tail) =
      some (.base (.base (.base (.core (.branch condition 3)))),2)) :
    ∃ out, RuntimeCore.Steps 2 before out ∧ SectorLisp.X86.BiosExecution 2 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if conditionHolds before.flags condition then BitVec.ofNat 16 next else BitVec.ofNat 16 (site+8)) ∧
      out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs ∧ out.flags = before.flags := by
  have branchWindow := congrArg (List.take 2) window
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 2).take 3) window
  have jumpWindow := congrArg (fun bytes : List Byte => (bytes.drop 5).take 3) window
  have skipRelative : site+2-image.layout.codeStart = site-image.layout.codeStart+2 := by omega
  have jumpRelative : site+5-image.layout.codeStart = site-image.layout.codeStart+5 := by omega
  let branch := nativeBranchState condition before
  have first : RuntimeCore.Step before branch :=
    fullImage_literal_two_runtime_step (b0 := opcode) (b1 := 3) base
      (by simpa [List.take_take,List.map_append] using branchWindow)
      pre.nativeCode pre.codeSegment entry opcodeSmall (by decide) recognized
  have frame := branch_frame condition before
  have branchPre : FullImageExecutionPre image semantic branch limit reserve := readonly_pre compiled pre frame
  have branchKeyboard := keyboard.memory_frame (out := branch) frame.1
  by_cases taken : conditionHolds before.flags condition = true
  · have ip : branch.ip = BitVec.ofNat 16 (site+5) := by
      simp [branch,nativeBranchState,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,setIp,taken,entry,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    let out := RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 (next+65536-(site+8)))) 3 branch
    have second : RuntimeCore.Step branch out :=
      fullImage_native_relative_jump_runtime_step (site := site+5) (target := next) (by omega)
        (by simpa [List.drop_take,List.take_take,List.drop_drop,jumpRelative,List.map_append,relativeBytes,wordBytes,Nat.add_assoc] using jumpWindow)
        branchPre.nativeCode branchPre.codeSegment ip
    have jumpFrame : out.memory = branch.memory ∧ out.segments = branch.segments ∧ out.regs = branch.regs ∧ out.flags = branch.flags := ⟨rfl,rfl,rfl,rfl⟩
    have finalIp : out.ip = BitVec.ofNat 16 next := by
      simpa [out,Nat.add_assoc] using resolvedRuntimePatch_execute_ip branch (site+5) next (by omega) ip
    refine ⟨out,.succ first (.succ second (.zero _)),bios_execution_base_steps (.succ first (.succ second (.zero _))) world,
      readonly_pre compiled branchPre jumpFrame,branchKeyboard.memory_frame jumpFrame.1,?_,
      jumpFrame.1.trans frame.1,jumpFrame.2.1.trans frame.2.1,jumpFrame.2.2.1.trans frame.2.2.1,jumpFrame.2.2.2.trans frame.2.2.2⟩
    simpa only [taken,ite_true] using finalIp
  · have ip : branch.ip = BitVec.ofNat 16 (site+2) := by
      simp [branch,nativeBranchState,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,setIp,taken,entry,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    let out := RuntimeCore.execute false (.jumpRelative 3) 3 branch
    have second : RuntimeCore.Step branch out :=
      fullImage_literal_three_runtime_step (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
        (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative,List.map_append,relativeBytes,wordBytes] using skipWindow)
        branchPre.nativeCode branchPre.codeSegment ip (by decide) (by decide) (by decide) (by intro tail;rfl)
    have jumpFrame : out.memory = branch.memory ∧ out.segments = branch.segments ∧ out.regs = branch.regs ∧ out.flags = branch.flags := ⟨rfl,rfl,rfl,rfl⟩
    have finalIp : out.ip = BitVec.ofNat 16 (site+8) := by
      simp [out,RuntimeCore.execute,setIp,ip,BitVec.ofNat_add_ofNat,Nat.add_assoc]
    refine ⟨out,.succ first (.succ second (.zero _)),bios_execution_base_steps (.succ first (.succ second (.zero _))) world,
      readonly_pre compiled branchPre jumpFrame,branchKeyboard.memory_frame jumpFrame.1,?_,
      jumpFrame.1.trans frame.1,jumpFrame.2.1.trans frame.2.1,jumpFrame.2.2.1.trans frame.2.2.1,jumpFrame.2.2.2.trans frame.2.2.2⟩
    simpa [taken] using finalIp
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_branch_trampoline
