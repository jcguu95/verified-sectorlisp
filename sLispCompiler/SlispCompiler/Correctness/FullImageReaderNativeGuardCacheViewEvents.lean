import SlispCompiler.Correctness.FullImageReaderGuard3CacheViewEvents
import SlispCompiler.Correctness.FullImageReadGuardBytes
import SlispCompiler.Correctness.FullImageInternGuardBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Compiler-derived guard bytes for actual native8/12; aided by Muse Spark and Codex. -/
theorem fullCompile_reader_native_guard_cache_view_events (opening : Bool) {text : String} {image : Image} {target : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {cache : Word} {scratch : Nat} {token : List Byte}
    {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels (if opening then 8 else 12)=.ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=3 ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧ final.bus.machine.arch.ip = BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have selected : ∃ actual, lookupLabel image.labels (if opening then 8 else 12)=.ok actual ∧
      image.layout.codeStart≤actual ∧ (image.code.drop (actual-image.layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
    cases opening
    · simpa only [NativeInternGuardNormalCodeProvenance,Bool.false_eq_true,↓reduceIte] using fullCompile_nativeInternGuardCode compiled
    · simpa only [NativeReadGuardNormalCodeProvenance,↓reduceIte] using fullCompile_nativeReadGuardCode compiled
  obtain ⟨actual,actualFound,base,whole⟩ := selected
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  exact fullImage_reader_guard3_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard
    ⟨base,whole⟩ entry tokenRep safe platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_native_guard_cache_view_events
