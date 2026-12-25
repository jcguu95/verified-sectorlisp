import SlispCompiler.Correctness.FullImageNativeCallCacheViewEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardCache
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual current native label21 E8 and resolved raw149 provenance, with the
natural post-MOV queue/cursor and explicit BP resource view.
aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_call
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve childReserve scratch : Nat}
    {cache keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (covered : 2+childReserve≤reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+6))
    (queue : before.bus.machine.prefetch.bytes=if (target+4)%2=0 then [] else [0xe8])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if (target+4)%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch (target+6) 149 ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 149 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (target+9) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit childReserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      (∀ reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨actual,echo,actualFound,echoFound,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have raw := fullCompile_rawLabel149 compiled
  rw [raw] at echoFound
  have echoEq : echo=149 := (Except.ok.inj echoFound).symm
  subst echo
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8]++relativeBytes 149 (target+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have callLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+6)
      ([0xe8]++relativeBytes 149 ((target+6)+3)) := by
    intro i byte selected
    have dropped : (([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8]++relativeBytes 149 (target+9)).map (BitVec.ofNat 8)).drop 6=
        ([0xe8]++relativeBytes 149 ((target+6)+3)).map (BitVec.ofNat 8) := by simp [Nat.add_assoc]
    have wholeSelected := congrArg (fun bytes : List Byte => bytes[i]?) dropped
    simp only [List.getElem?_drop] at wholeSelected
    have loaded := literal (6+i) byte (wholeSelected.trans selected)
    simpa [Nat.add_assoc] using loaded
  have bound : target+9≤65536 := by
    have length := congrArg List.length whole
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := !decide ((target+4)%2=0)
  have naturalQueue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [] := by
    by_cases even : (target+4)%2=0 <;> simpa [queued,even] using queue
  have naturalNext : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+6)+(if queued then 1 else 0)) := by
    by_cases even : (target+4)%2=0 <;> simpa [queued,even] using next
  have oddQueued : queued=true → (target+6)%2=1 := by
    intro selected
    have notEven : (target+4)%2≠0 := by intro even;simp [queued,even] at selected
    omega
  have result := fullImage_native_call_cache_view_events queued world profiles haltProfile waitProfile compiled pre covered
    tokenRep high keyboard callLiteral cs fixed (by omega) entry naturalQueue naturalNext oddQueued platform ready
  simpa [Nat.add_assoc] using result
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_call
