import SlispCompiler.Correctness.FullImageTokenTerminateEnvironment
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The real label22 guard checks live DI/DS:FFFE before terminating the token.
Aided by Muse Spark and Codex. -/
/-- Actual guard reaches MOV[DI],BH in three BIOS CPU steps from the current
live buffer scalar, retaining all registers, token RAM, full resources/queue. -/
theorem fullCompile_getToken_finish_guard {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 22 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat) :
    ∃ out, SectorLisp.X86.BiosExecution 3 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = BitVec.ofNat 16 (target+12) ∧ out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs := by
  obtain ⟨actual,error,actualFound,_,base,whole,_⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have cmpWindow := congrArg (List.take 4) whole
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 8) whole
  let compared := nativeGetTokenBufferCompared before
  have first : RuntimeCore.Step before compared := fullImage_literal_four_runtime_step
    (b0 := 0x3b) (b1 := 0x3e) (b2 := 0xfe) (b3 := 0xff) base
    (by simpa [List.take_take,List.map_append] using cmpWindow) pre.nativeCode pre.codeSegment entry
    (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have memory : compared.memory = before.memory := rfl
  have segments : compared.segments = before.segments := rfl
  have regs : compared.regs = before.regs := rfl
  have direction : compared.flags.direction = before.flags.direction := rfl
  have current := pre.scratch_readonly (out := compared) compiled memory segments
    (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction
  have queue := keyboard.memory_frame (out := compared) memory
  have ip : compared.ip = BitVec.ofNat 16 (target+4) := by
    change before.ip+4 = _
    rw [entry]
    exact BitVec.ofNat_add_ofNat target 4
  have relative : target+4-image.layout.codeStart = target-image.layout.codeStart+4 := by omega
  have bound : target+12 ≤ 65536 := by
    have length := congrArg List.length whole
    simp only [List.length_take,List.length_drop,List.length_map] at length
    have literalLength : ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+12)).length = 12 := by simp [relativeBytes,wordBytes]
    rw [literalLength] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  obtain ⟨out,_,last,outPre,outQueue,outIp,lastMemory,lastSegments,lastRegs,_⟩ :=
    fullImage_native_branch_trampoline (site := target+4) (next := error) (condition := .above) (opcode := 0x77)
      compiled current queue (by omega) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,Nat.add_assoc,List.map_append,relativeBytes,wordBytes] using branchWindow)
      ip (by decide) (by intro tail;rfl)
  have noAbove : conditionHolds compared.flags .above = false := nativeGetTokenBuffer_not_above before safe
  have finalIp : out.ip = BitVec.ofNat 16 (target+12) := by simpa [noAbove,Nat.add_assoc] using outIp
  exact ⟨out,by simpa using bios_execution_append (bios_execution_base_steps (.succ first (.zero _)) world) last,
    outPre,outQueue,finalIp,lastMemory.trans memory,lastSegments.trans segments,lastRegs.trans regs⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_finish_guard
