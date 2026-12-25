import SlispCompiler.Correctness.FullImageLiteralFourStep
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual live buffer guard, aided by Muse Spark and Codex. -/
def nativeGetTokenBufferCmp : RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .di) (.memory ⟨none,none,0xfffe,.ds⟩))))
def nativeGetTokenBufferCompared (before : State) := RuntimeCore.execute false nativeGetTokenBufferCmp 4 before

def nativeGetTokenBufferJa : RuntimeCore.Instruction := .base (.base (.core (.branch .above 3)))
def nativeGetTokenBufferBranched (before : State) := RuntimeCore.execute false nativeGetTokenBufferJa 2 (nativeGetTokenBufferCompared before)
def nativeGetTokenBufferStoreReady (before : State) := RuntimeCore.execute false (.jumpRelative 3) 3 (nativeGetTokenBufferBranched before)

private theorem cmp_frame (before : State) :
    (nativeGetTokenBufferCompared before).memory = before.memory ∧
    (nativeGetTokenBufferCompared before).segments = before.segments ∧
    (nativeGetTokenBufferCompared before).regs = before.regs ∧
    (nativeGetTokenBufferCompared before).flags.direction = before.flags.direction := ⟨rfl,rfl,rfl,rfl⟩

/-- Above is false from the current DI/live DS:FFFE scalar, not a trace oracle. -/
theorem nativeGetTokenBuffer_not_above (before : State)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat) :
    conditionHolds (nativeGetTokenBufferCompared before).flags .above = false := by
  have carry : (nativeGetTokenBufferCompared before).flags.carry =
      decide ((before.regs .di).toNat < (loadWord before .ds 0xfffe).toNat) := rfl
  have zero : (nativeGetTokenBufferCompared before).flags.zero =
      (before.regs .di-loadWord before .ds 0xfffe == 0) := rfl
  by_cases lower : (before.regs .di).toNat < (loadWord before .ds 0xfffe).toNat
  · have chosen : (nativeGetTokenBufferCompared before).flags.carry = true := carry.trans (by simp only [lower,decide_true])
    simp only [conditionHolds,chosen,Bool.true_or,Bool.not_true]
  · have equal : before.regs .di = loadWord before .ds 0xfffe := BitVec.eq_of_toNat_eq (by omega)
    have chosen : (nativeGetTokenBufferCompared before).flags.zero = true := by rw [zero,equal];simp
    simp only [conditionHolds,chosen,Bool.or_true,Bool.not_true]

private theorem ja_frame (before : State) :
    (RuntimeCore.execute false nativeGetTokenBufferJa 2 before).memory = before.memory ∧
    (RuntimeCore.execute false nativeGetTokenBufferJa 2 before).segments = before.segments ∧
    (RuntimeCore.execute false nativeGetTokenBufferJa 2 before).regs = before.regs ∧
    (RuntimeCore.execute false nativeGetTokenBufferJa 2 before).flags = before.flags := by
  by_cases taken : conditionHolds before.flags .above = true <;>
    simp [nativeGetTokenBufferJa,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,taken]

/-- Actual CMP/JA/E9 reaches the STOSB site in three architecture steps,
preserving original full resources, RAM, registers and the initial queue. -/
theorem fullCompile_getToken_buffer_guard {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+12))
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat) :
    ArchitectureCore.Steps 3 before (nativeGetTokenBufferStoreReady before) ∧
    FullImageExecutionPre image semantic (nativeGetTokenBufferStoreReady before) limit reserve ∧
    FullImageKeyboardEnvironment (nativeGetTokenBufferStoreReady before) world cursor ∧
    (nativeGetTokenBufferStoreReady before).ip = BitVec.ofNat 16 (target+24) ∧
    (nativeGetTokenBufferStoreReady before).memory = before.memory ∧
    (nativeGetTokenBufferStoreReady before).segments = before.segments ∧
    (nativeGetTokenBufferStoreReady before).regs = before.regs := by
  obtain ⟨actual,error,actualFound,_,base,whole,_,_⟩ := fullCompile_getToken_buffer_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have cmpWindow := congrArg (List.take 4) whole
  have jaWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 2) whole
  have skipWindow := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) whole
  have cmpRelative : target+12-image.layout.codeStart = target-image.layout.codeStart+12 := by omega
  have jaRelative : target+16-image.layout.codeStart = target-image.layout.codeStart+12+4 := by omega
  have skipRelative : target+18-image.layout.codeStart = target-image.layout.codeStart+12+6 := by omega
  let compared := nativeGetTokenBufferCompared before
  let branched := nativeGetTokenBufferBranched before
  let out := nativeGetTokenBufferStoreReady before
  have first : ArchitectureCore.Step before compared :=
    fullImage_literal_four_step (b0 := 0x3b) (b1 := 0x3e) (b2 := 0xfe) (b3 := 0xff) (by omega)
      (by simpa [List.take_take,cmpRelative,List.map_append,relativeBytes,wordBytes] using cmpWindow)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have cmp := cmp_frame before
  have cmpPre : FullImageExecutionPre image semantic compared limit reserve := pre.scratch_readonly compiled cmp.1 cmp.2.1
    (congrFun cmp.2.2.1 .cx) (congrFun cmp.2.2.1 .bp) (congrFun cmp.2.2.1 .sp) (congrFun cmp.2.2.1 .bx) cmp.2.2.2
  have cmpIp : compared.ip = BitVec.ofNat 16 (target+16) := by
    change before.ip+4 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 4
  have second : ArchitectureCore.Step compared branched :=
    fullImage_literal_two_step (b0 := 0x77) (b1 := 3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,jaRelative,List.map_append,relativeBytes,wordBytes] using jaWindow)
      cmpPre.nativeCode cmpPre.codeSegment cmpIp (by decide) (by decide) (by intro tail;rfl)
  have ja := ja_frame compared
  have jaPre : FullImageExecutionPre image semantic branched limit reserve := cmpPre.scratch_readonly compiled ja.1 ja.2.1
    (congrFun ja.2.2.1 .cx) (congrFun ja.2.2.1 .bp) (congrFun ja.2.2.1 .sp) (congrFun ja.2.2.1 .bx) (congrArg Flags.direction ja.2.2.2)
  have noAbove : conditionHolds compared.flags .above = false := nativeGetTokenBuffer_not_above before safe
  have jaIp : branched.ip = BitVec.ofNat 16 (target+18) := by
    change (RuntimeCore.execute false nativeGetTokenBufferJa 2 compared).ip = _
    simp [nativeGetTokenBufferJa,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,noAbove,cmpIp,BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have third : ArchitectureCore.Step branched out :=
    fullImage_literal_three_step (b0 := 0xe9) (b1 := 3) (b2 := 0) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,skipRelative,List.map_append,relativeBytes,wordBytes] using skipWindow)
      jaPre.nativeCode jaPre.codeSegment jaIp (by decide) (by decide) (by decide) (by intro tail;rfl)
  have skip : out.memory = branched.memory ∧ out.segments = branched.segments ∧ out.regs = branched.regs ∧ out.flags = branched.flags := ⟨rfl,rfl,rfl,rfl⟩
  have finalPre := jaPre.scratch_readonly (out := out) compiled skip.1 skip.2.1
    (congrFun skip.2.2.1 .cx) (congrFun skip.2.2.1 .bp) (congrFun skip.2.2.1 .sp) (congrFun skip.2.2.1 .bx) (congrArg Flags.direction skip.2.2.2)
  have memory := skip.1.trans (ja.1.trans cmp.1)
  have finalIp : out.ip = BitVec.ofNat 16 (target+24) := by
    change (RuntimeCore.execute false (.jumpRelative 3) 3 branched).ip = _
    simp [RuntimeCore.execute,setIp,jaIp,BitVec.ofNat_add_ofNat,Nat.add_assoc]
  exact ⟨.succ first (.succ second (.succ third (.zero _))),finalPre,
    keyboard.memory_frame memory,finalIp,memory,skip.2.1.trans (ja.2.1.trans cmp.2.1),skip.2.2.1.trans (ja.2.2.1.trans cmp.2.2.1)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeGetTokenBuffer_not_above
#print axioms SlispCompiler.Correctness.fullCompile_getToken_buffer_guard
