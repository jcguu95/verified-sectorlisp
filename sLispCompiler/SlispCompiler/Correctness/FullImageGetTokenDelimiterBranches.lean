import SlispCompiler.Correctness.FullImageGetTokenDelimiterCompare
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual delimiter branch targets under current resource/queue frames.
Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_delimiter_branch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+21)) :
    ∃ out, RuntimeCore.Steps 2 before out ∧ SectorLisp.X86.BiosExecution 2 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if conditionHolds before.flags .belowOrEqual then BitVec.ofNat 16 (target+40) else BitVec.ofNat 16 (target+29)) ∧
      out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs ∧ out.flags = before.flags := by
  obtain ⟨actual,next,actualFound,_,_,base,whole,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 2).take 8) whole
  have relative : target+21-image.layout.codeStart = target-image.layout.codeStart+21 := by omega
  have bound := fullCompile_getToken_delimiter_bound compiled found
  simpa only [Nat.add_assoc] using fullImage_native_branch_trampoline (site := target+21) (next := target+40)
    (condition := .belowOrEqual) (opcode := 0x76) compiled pre keyboard (by omega) (by omega)
    (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,Nat.add_assoc,List.map_append,relativeBytes,wordBytes] using branchWindow)
    entry (by decide) (by intro tail;rfl)

theorem fullCompile_getToken_look_paren_branch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+32)) :
    ∃ next out, lookupLabel image.labels 20 = .ok next ∧ RuntimeCore.Steps 2 before out ∧
      SectorLisp.X86.BiosExecution 2 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if conditionHolds before.flags .above then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) ∧
      out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs ∧ out.flags = before.flags := by
  obtain ⟨actual,next,actualFound,nextFound,_,base,_,whole⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 3).take 8) whole
  have relative : target+32-image.layout.codeStart = target-image.layout.codeStart+32 := by omega
  have bound := fullCompile_getToken_delimiter_bound compiled found
  obtain ⟨out,steps,bios,post,queue,ip,memory,segments,regs,flags⟩ :=
    fullImage_native_branch_trampoline (site := target+32) (next := next) (condition := .above) (opcode := 0x77)
      compiled pre keyboard (by omega) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,Nat.add_assoc,List.map_append,relativeBytes,wordBytes] using branchWindow)
      entry (by decide) (by intro tail;rfl)
  exact ⟨next,out,nextFound,steps,bios,post,queue,by simpa [Nat.add_assoc] using ip,memory,segments,regs,flags⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_delimiter_branch
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_paren_branch
