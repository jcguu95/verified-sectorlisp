import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
import SlispCompiler.Correctness.FullImageEchoCallerByteFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual initial keyboard/caller writes: cursor word and original stack12.
Aided by Muse Spark and Codex. -/
structure FullImageKeyboardMemoryFrame (before out : State) : Prop where
  segments : out.segments = before.segments
  bytes : ∀ point : Address, (point.toNat < 196864 ∨ 196866 ≤ point.toNat) →
    (point.toNat < 31744+(before.regs .sp).toNat-12 ∨
      31744+(before.regs .sp).toNat ≤ point.toNat) → out.memory point = before.memory point

private theorem native_call_segments (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments = machine.segments := rfl

private theorem keyboard_clear_segments (machine : State) :
    (fullImageGetTokenKeyboardCleared machine).segments = machine.segments := rfl

private theorem keyboard_clear_sp (machine : State) :
    (fullImageGetTokenKeyboardCleared machine).regs .sp = machine.regs .sp := rfl

/-- Actual MOV BP,AX and near CALL change RAM only in the two return bytes. -/
theorem fullImage_native_cache_call_byte_frame {machine : State} {target : Nat}
    (ss : machine.segments .ss = 0x7c0) (lower : 2 ≤ (machine.regs .sp).toNat)
    (point : Address) (outside : point.toNat < 31744+(machine.regs .sp).toNat-2 ∨
      31744+(machine.regs .sp).toNat ≤ point.toNat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).memory point = machine.memory point := by
  have offset : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (machine.segments .ss) (machine.regs .sp-2)).toNat =
      31744+(machine.regs .sp).toNat-2 := by
    rw [ss, physical_boot_toNat, offset]
    omega
  change write16 machine.memory (physical (machine.segments .ss) (machine.regs .sp-2)) _ point = _
  exact write16_interval_frame (lower := 31744+(machine.regs .sp).toNat-2)
    (upper := 31744+(machine.regs .sp).toNat)
    (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) outside

private theorem keyboard_clear_memory (machine : State) :
    (fullImageGetTokenKeyboardCleared machine).memory = machine.memory := rfl

/-- The initial thirteen keyboard steps and two native caller steps preserve
all original RAM outside the cursor word and original twelve-byte scratch. -/
theorem fullCompile_getToken_keyboard_queue_caller_memory {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
    let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
    FullImageKeyboardMemoryFrame before called := by
  let cleared := fullImageGetTokenKeyboardCleared before
  let returned := fullImageKeyboardQueueReturned cleared flagsImage
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have ss : cleared.segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout cleared := ⟨ss,
    by have lower : 512+reserve ≤ (cleared.regs .sp).toNat := clearPre.room.lower; omega, clearPre.room.upper⟩
  have abi := fullImage_keyboard_queue_call_abi (before := cleared) decoded valid loaded vector keys layout available
    (fullImage_getToken_keyboard_clear_function before) clearPre.bx
  have control := fullImage_keyboard_queue_control_return (before := cleared) decoded valid loaded vector keys layout available
    (fullImage_getToken_keyboard_clear_function before)
  have returnedSp : returned.regs .sp = before.regs .sp :=
    control.2.2.2.1.trans (keyboard_clear_sp before)
  have returnedSs : returned.segments .ss = 0x7c0 := (congrFun abi.2.1 .ss).trans ss
  refine ⟨(native_call_segments returned target).trans (abi.2.1.trans (keyboard_clear_segments before)), ?_⟩
  intro point privateOutside stackOutside
  have near := fullImage_native_cache_call_byte_frame (target := target) returnedSs
    (by rw [returnedSp]; have lower := pre.room.lower; omega) point
    (by rw [returnedSp]; rcases stackOutside with left | right; exact Or.inl (by omega); exact Or.inr right)
  have keyboardBytes : returned.memory point = cleared.memory point :=
    fullImage_keyboard_queue_call_global_frame (before := cleared) (point := point) (image := flagsImage) loaded vector layout
    privateOutside (by rw [keyboard_clear_sp]; exact stackOutside)
  exact near.trans (keyboardBytes.trans (congrFun (keyboard_clear_memory before) point))

/-- Echo uses six bytes below SP-2, a subset of the original stack12;
composition retains the actual caller RAM without a canonical replacement. -/
theorem FullImageKeyboardMemoryFrame.echo {before called out : State}
    (caller : FullImageKeyboardMemoryFrame before called)
    (echo : FullImageEchoMemoryFrame called out)
    (stack : (called.regs .sp).toNat = (before.regs .sp).toNat-2)
    (lower : 12 ≤ (before.regs .sp).toNat) : FullImageKeyboardMemoryFrame before out := by
  refine ⟨echo.segments.trans caller.segments, ?_⟩
  intro point privateOutside stackOutside
  have echoBytes := echo.bytes point (by
    rw [stack]
    rcases stackOutside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega))
  exact echoBytes.trans (caller.bytes point privateOutside stackOutside)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_cache_call_byte_frame
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.echo
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_caller_memory
