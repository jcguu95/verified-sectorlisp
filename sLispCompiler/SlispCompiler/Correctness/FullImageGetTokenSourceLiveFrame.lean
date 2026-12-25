import SlispCompiler.Correctness.FullImageGetTokenBufferStore
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Live source buffer and input metadata, aided by Muse Spark and Codex. -/
private theorem patched_entry_frame (machine : State) (target : Nat) :
    (fullImageGetTokenPatchedAfter machine target).memory = (getObjectTokenCall machine).memory ∧
    (fullImageGetTokenPatchedAfter machine target).segments = (getObjectTokenCall machine).segments ∧
    (fullImageGetTokenPatchedAfter machine target).regs = (getObjectTokenCall machine).regs ∧
    (fullImageGetTokenPatchedAfter machine target).flags.direction = (getObjectTokenCall machine).flags.direction := by
  simp only [fullImageGetTokenPatchedAfter, RuntimeCore.execute, setIp]
  exact ⟨True.intro,True.intro,True.intro,True.intro⟩

theorem fullImage_getToken_source_buffer_frame {machine : State} {target : Nat}
    (ds : machine.segments .ds = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 2 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768) :
    loadWord (fullImageGetTokenPatchedAfter machine target) .ds 0xfffe = loadWord machine .ds 0xfffe := by
  have point : (physical (machine.segments .ds) (0xfffe : Word)).toNat = 97278 := by
    rw [ds, physical_boot_toNat]
    rfl
  have next := address_next_toNat (show (physical (machine.segments .ds) (0xfffe : Word)).toNat+1 < 1048576 by rw [point]; decide)
  have byte (p : Address) (high : 31744+(machine.regs .sp).toNat ≤ p.toNat) :
      (getObjectTokenCall machine).memory p = machine.memory p := by
    simp only [getObjectTokenCall, SectorLisp.X86.execute, setReg, setIp, storeWord, setMemory]
    have offset : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
    have address : (physical (machine.segments .ss) (machine.regs .sp-2)).toNat =
        31744+(machine.regs .sp).toNat-2 := by rw [ss,physical_boot_toNat,offset]; omega
    exact write16_interval_frame (lower := 31744+(machine.regs .sp).toNat-2)
      (upper := 31744+(machine.regs .sp).toNat)
      (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) (Or.inr high)
  have first := byte (physical (machine.segments .ds) (0xfffe : Word)) (by rw [point]; omega)
  have second := byte (physical (machine.segments .ds) (0xfffe : Word)+1) (by rw [next,point]; omega)
  have patch := patched_entry_frame machine target
  have callSegments : (getObjectTokenCall machine).segments = machine.segments := rfl
  unfold loadWord read16
  rw [patch.1, patch.2.1, callSegments, first, second]


private theorem initialize_frame (before : State) :
    (getTokenEnter before).memory = before.memory ∧ (getTokenEnter before).segments = before.segments ∧
    (getTokenEnter before).regs .dx = before.regs .dx := ⟨rfl,rfl,rfl⟩

private theorem initialized_frame (machine : State) (target : Nat) :
    let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
    entered.memory = (fullImageGetTokenPatchedAfter machine target).memory ∧
    entered.segments = (fullImageGetTokenPatchedAfter machine target).segments ∧
    entered.regs .dx = machine.regs .dx := by
  let patched := fullImageGetTokenPatchedAfter machine target
  let compared := fullImageGetTokenGuardAfterCmp machine target
  let branched := fullImageGetTokenGuardAfterBranch machine target
  let skipped := fullImageGetTokenGuardAfterSkip machine target
  have cmpMemory : compared.memory = patched.memory := nativeCons_cmp_memory patched
  have cmpSegments : compared.segments = patched.segments := nativeCons_cmp_segments patched
  have cmpRegs : compared.regs = patched.regs := nativeCons_cmp_registers patched
  have branchMemory : branched.memory = compared.memory := nativeCons_guardBranch_memory compared
  have branchSegments : branched.segments = compared.segments := nativeCons_guardBranch_segments compared
  have branchRegs : branched.regs = compared.regs := nativeCons_guardBranch_registers compared
  have skipMemory : skipped.memory = branched.memory := nativeCons_guardSkip_memory branched
  have skipSegments : skipped.segments = branched.segments := nativeCons_guardSkip_segments branched
  have skipRegs : skipped.regs = branched.regs := nativeCons_guardSkip_registers branched
  have enteredMemory : (getTokenEnter skipped).memory = skipped.memory := (initialize_frame skipped).1
  have enteredSegments : (getTokenEnter skipped).segments = skipped.segments := (initialize_frame skipped).2.1
  have enteredDx : (getTokenEnter skipped).regs .dx = skipped.regs .dx := (initialize_frame skipped).2.2
  have patchedDx : patched.regs .dx = machine.regs .dx :=
    (congrFun (patched_entry_frame machine target).2.2.1 .dx).trans
      ((get_object_token_call_registers machine).2.1 .dx (by decide))
  exact ⟨enteredMemory.trans (skipMemory.trans (branchMemory.trans cmpMemory)),
    enteredSegments.trans (skipSegments.trans (branchSegments.trans cmpSegments)),
    enteredDx.trans ((congrFun skipRegs .dx).trans ((congrFun branchRegs .dx).trans ((congrFun cmpRegs .dx).trans patchedDx)))⟩

private theorem dl_frame {before after : State} (dx : after.regs .dx = before.regs .dx) :
    readByteReg after .dl = readByteReg before .dl := by
  change BitVec.ofNat 8 ((after.regs .dx).toNat/1) = _
  rw [dx]
  rfl

/-- Source CALL/patch/guard/MOV DI,CX preserve the actual live buffer word
and original DL, independently of a complete initial RAM snapshot. -/
theorem fullImage_getToken_initialized_live_frame {machine : State} {target : Nat}
    (ds : machine.segments .ds = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 2 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768) :
    let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
    loadWord entered .ds 0xfffe = loadWord machine .ds 0xfffe ∧
    readByteReg entered .dl = readByteReg machine .dl := by
  have frame := initialized_frame machine target
  refine ⟨?_,?_⟩
  · have word := fullImage_getToken_source_buffer_frame (target := target) ds ss lower upper
    unfold loadWord
    rw [frame.1,frame.2.1]
    exact word
  · exact dl_frame frame.2.2

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_source_buffer_frame
#print axioms SlispCompiler.Correctness.fullImage_getToken_initialized_live_frame
