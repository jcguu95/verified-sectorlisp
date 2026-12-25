import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueProtectedReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Genuine source READ prefix transports original resources into native scan.
Aided by Muse Spark and Codex. -/
private theorem object_call_native_frame (machine : State) :
    (getObjectTokenCall machine).memory = (fullImageGetTokenRawCalled machine 0 86).memory ∧
    (getObjectTokenCall machine).segments = (fullImageGetTokenRawCalled machine 0 86).segments ∧
    (getObjectTokenCall machine).regs = (fullImageGetTokenRawCalled machine 0 86).regs ∧
    (getObjectTokenCall machine).flags.direction = (fullImageGetTokenRawCalled machine 0 86).flags.direction := by
  simp only [getObjectTokenCall, fullImageGetTokenRawCalled, nativeGetTokenRawCallInstruction,
    RuntimeCore.execute, LogicCore.execute, FullCore.execute, SectorLisp.X86.execute,
    setMemory, setReg, setIp, storeWord]
  exact ⟨True.intro,True.intro,True.intro,True.intro⟩

private theorem patched_entry_frame (machine : State) (target : Nat) :
    (fullImageGetTokenPatchedAfter machine target).memory = (getObjectTokenCall machine).memory ∧
    (fullImageGetTokenPatchedAfter machine target).segments = (getObjectTokenCall machine).segments ∧
    (fullImageGetTokenPatchedAfter machine target).regs = (getObjectTokenCall machine).regs ∧
    (fullImageGetTokenPatchedAfter machine target).flags.direction = (getObjectTokenCall machine).flags.direction := by
  simp only [fullImageGetTokenPatchedAfter, RuntimeCore.execute, setIp]
  exact ⟨True.intro,True.intro,True.intro,True.intro⟩

/-- Only the real CALL word is charged: no legacy code premise, original data
snapshot, large guard reserve, or successful scanner return is supplied. -/
theorem fullImage_getToken_source_entry_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve target : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic machine limit reserve) (covered : 2 ≤ reserve) :
    FullImageExecutionPre image semantic (fullImageGetTokenPatchedAfter machine target) limit (reserve-2) := by
  have native := fullImage_getToken_raw_call_common (target := 0) (rawTarget := 86)
    compiled pre (childReserve := reserve-2) (by omega)
  have frame := object_call_native_frame machine
  have called := native.scratch_readonly (out := getObjectTokenCall machine) compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp)
    (congrFun frame.2.2.1 .sp) (congrFun frame.2.2.1 .bx) frame.2.2.2
  have patch := patched_entry_frame machine target
  exact called.scratch_readonly (out := fullImageGetTokenPatchedAfter machine target) compiled patch.1 patch.2.1
    (congrFun patch.2.2.1 .cx) (congrFun patch.2.2.1 .bp)
    (congrFun patch.2.2.1 .sp) (congrFun patch.2.2.1 .bx) patch.2.2.2

/-- The exact source stack-boundary word survives CALL and patch jump under
the current live stack layout, independently of a complete initial snapshot. -/
theorem fullImage_getToken_source_boundary_frame {machine : State} {target : Nat}
    (ds : machine.segments .ds = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 2 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768) :
    loadWord (fullImageGetTokenPatchedAfter machine target) .ds 0xfffc = loadWord machine .ds 0xfffc := by
  have point : (physical (machine.segments .ds) (0xfffc : Word)).toNat = 97276 := by
    rw [ds, physical_boot_toNat]
    rfl
  have next := address_next_toNat (show (physical (machine.segments .ds) (0xfffc : Word)).toNat+1 < 1048576 by rw [point]; decide)
  have byte (p : Address) (high : 31744+(machine.regs .sp).toNat ≤ p.toNat) :
      (getObjectTokenCall machine).memory p = machine.memory p := by
    simp only [getObjectTokenCall, SectorLisp.X86.execute, setReg, setIp, storeWord, setMemory]
    have offset : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
    have address : (physical (machine.segments .ss) (machine.regs .sp-2)).toNat =
        31744+(machine.regs .sp).toNat-2 := by rw [ss,physical_boot_toNat,offset]; omega
    exact write16_interval_frame (lower := 31744+(machine.regs .sp).toNat-2)
      (upper := 31744+(machine.regs .sp).toNat)
      (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) (Or.inr high)
  have first := byte (physical (machine.segments .ds) (0xfffc : Word)) (by rw [point]; omega)
  have second := byte (physical (machine.segments .ds) (0xfffc : Word)+1) (by rw [next,point]; omega)
  have patch := patched_entry_frame machine target
  have callSegments : (getObjectTokenCall machine).segments = machine.segments := rfl
  unfold loadWord read16
  rw [patch.1, patch.2.1, callSegments, first, second]

/-- Actual raw182 CALL and patched raw86 jump reach native label9 with full
original-resource charge, a repeatable initial RAM queue, live boundary word,
return185 and resolved IP at the SAME two-step endpoint. -/
theorem fullCompile_getToken_source_entry_resources {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 2 machine (fullImageGetTokenPatchedAfter machine target) ∧
      FullImageExecutionPre image semantic (fullImageGetTokenPatchedAfter machine target) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageGetTokenPatchedAfter machine target) world cursor ∧
      loadWord (getObjectTokenCall machine) .ss ((getObjectTokenCall machine).regs .sp) = 185 ∧
      (fullImageGetTokenPatchedAfter machine target).ip = BitVec.ofNat 16 target ∧
      loadWord (fullImageGetTokenPatchedAfter machine target) .ds 0xfffc = loadWord machine .ds 0xfffc := by
  obtain ⟨target,found,steps,word,_,_,_⟩ := fullCompile_getToken_native_entry compiled pre
  have original := pre.toFullImageCallPre.toExecutionPre
  have common := fullImage_getToken_source_entry_common (target := target) compiled original pre.callReserve
  have ds : machine.segments .ds = 0x7c0 := by
    rw [original.dataSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have ss : machine.segments .ss = 0x7c0 := by
    rw [original.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have lower : 2 ≤ (machine.regs .sp).toNat := by have lower := original.room.lower; omega
  have called := (keyboard.raw_call (target := 0) (rawTarget := 86) ss lower).memory_frame (out := getObjectTokenCall machine)
    (object_call_native_frame machine).1
  have ready := called.memory_frame (out := fullImageGetTokenPatchedAfter machine target) (patched_entry_frame machine target).1
  have rawIp : (getObjectTokenCall machine).ip = 86 := by
    simp [getObjectTokenCall, SectorLisp.X86.execute, setReg, setIp, pre.entry]
  exact ⟨target,found,steps,common,ready,word,
    resolvedRuntimePatch_execute_ip (getObjectTokenCall machine) 86 target (by decide) rawIp,
    fullImage_getToken_source_boundary_frame ds ss lower original.room.upper⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_source_entry_common
#print axioms SlispCompiler.Correctness.fullImage_getToken_source_boundary_frame
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_entry_resources
