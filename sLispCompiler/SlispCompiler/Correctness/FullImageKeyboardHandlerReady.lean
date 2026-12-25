import SlispCompiler.Correctness.FullImageKeyboardRestoreTailReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Export quiet at the same complete actual handler and dynamic IRET endpoint.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_handler_ready
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=0) (available : world.keys=key::remaining) (bx : before.bus.machine.arch.regs .bx=2)
    (lower : 6≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=11 ∧ SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.iretData (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs before.bus.machine.arch)) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+6 ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di ∧ final.bus.machine.arch.regs .ax=key.word ∧
      final.bus.machine.arch.segments .ss=before.bus.machine.arch.segments .ss ∧
      final.bus.machine.arch.segments .ds=before.bus.machine.arch.segments .ds ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) scratch token ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.inputs=before.inputs ∧ FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) ∧
      (final.bus.machine.arch.flags.trap=false → FullImageGcRecursiveEventQuiet before final) := by
  obtain ⟨one,events1,run1,number1,core1,arch1,ip1,_,_,ax1,cs1,_,token1,words1,quiet1,keyboard1⟩ :=
    fullImage_keyboard_prefix_cursor_store_control world profiles haltProfile waitProfile keyboard cs ss ds entry available bx lower upper tokenRep high platform quiet
  obtain ⟨final,events2,run2,number2,core2,arch2,_,ss2,ax2,inputs2,queue2,cursor2,token2,words2,keyboard2,quiet2⟩ :=
    fullImage_keyboard_restore_tail_ready {world with keys:=remaining} profiles haltProfile waitProfile keyboard1 cs1 ip1 token1 platform {quiet1 with inputs:=rfl}
  have combined : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (events1++events2) (.ordinary final) := by
    have append {a b c : RunControl.GlobalState Memory} {firstEvents lastEvents : List RunControl.Event}
        (first : RunControl.Steps environment profiles haltProfile waitProfile a firstEvents b)
        (last : RunControl.Steps environment profiles haltProfile waitProfile b lastEvents c) :
        RunControl.Steps environment profiles haltProfile waitProfile a (firstEvents++lastEvents) c := by
      induction first with
      | refl => exact last
      | next first tail ih => exact .next first (ih last)
    exact append run1 run2
  have combinedCore : SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch final.bus.machine.arch := by
    have append {n m : Nat} {a b c : ArchitecturalState} (first : SectorLisp.X86.ArchitectureCore.Steps n a b)
        (last : SectorLisp.X86.ArchitectureCore.Steps m b c) : SectorLisp.X86.ArchitectureCore.Steps (n+m) a c := by
      induction first with
      | zero => simpa using last
      | succ first rest ih =>
          have next := SectorLisp.X86.ArchitectureCore.Steps.succ first (ih last)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next
    exact append core1 core2
  have actual : final.bus.machine.arch=SectorLisp.X86.iretData (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs before.bus.machine.arch)) := by
    rw [arch2,arch1];rfl
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+6 := by
    rw [actual]
    change (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs before.bus.machine.arch)).regs .sp+6=_
    rw [fullImage_keyboard_queue_body_stack keyboard.code cs ss entry]
  have abi := fullImage_keyboard_queue_body_register_abi keyboard.code cs ss entry lower
  have di : final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di := by
    rw [actual]
    change (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs before.bus.machine.arch)).regs .di=_
    exact abi.1 .di (by decide)
  have dsPost : final.bus.machine.arch.segments .ds=before.bus.machine.arch.segments .ds := by
    rw [actual]
    change (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs before.bus.machine.arch)).segments .ds=_
    rw [abi.2]
  have ssPost : final.bus.machine.arch.segments .ss=before.bus.machine.arch.segments .ss := by rw [ss2,arch1];rfl
  have tokenActual : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨token2.bound,token2.nonzero,?_⟩
    intro i inside
    change final.bus.machine.arch.memory (SectorLisp.X86.physical (final.bus.machine.arch.segments .ds) (BitVec.ofNat 16 (scratch+i)))=token[i]
    rw [dsPost];exact token2.bytes i inside
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) := (words2 offset).trans (words1 offset above)
  have quietPost (trap : final.bus.machine.arch.flags.trap=false) : FullImageGcRecursiveEventQuiet before final :=
    {quiet2 trap with inputs:=(quiet2 trap).inputs.trans quiet1.inputs}
  exact ⟨final,events1++events2,combined,by simp only [List.length_append,number1,number2],combinedCore,
    actual,stack,di,ax2.trans ax1,ssPost,dsPost,queue2,cursor2,token2,tokenActual,words,inputs2.trans quiet1.inputs,keyboard2,quietPost⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_handler_ready
