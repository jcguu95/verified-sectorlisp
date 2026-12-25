import SlispCompiler.Correctness.FullImageInternDecSourceEvents
import SlispCompiler.Correctness.FullImageInternScanXorSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual DEC/XOR preserves the mismatch position and source SCAS entry.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_scan_entry_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+26))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (middle final : InputControl.State Memory) (first second : RunControl.Event),
      lookupLabel image.labels 31=.ok (target+29) ∧
      middle.bus.machine.arch=fullImageInternDecArch before.bus.machine.arch ∧
      final.bus.machine.arch=fullImageXorAxArch false middle.bus.machine.arch ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+29) ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di-1 ∧ final.bus.machine.arch.regs .ax=0 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0xae] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,found31,_,_,_,_⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨middle,first,_,run1,cpu1,core1,_,arch1,ip1,di1,regs1,memory1,segments1,resources1,token1,words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_intern_dec_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  obtain ⟨final,second,_,run2,cpu2,core2,_,arch2,ip2,ax2,regs2,memory2,segments2,resources2,token2,words2,queue2,cursor2,ready2,keyboard2⟩ :=
    fullCompile_intern_scan_xor_source_events world profiles haltProfile waitProfile compiled resources1 keyboard1 found ip1 token1 queue1 cursor1 platform (show FullImageNativeEventReady middle middle from {ready1 with inputs:=rfl})
  have di := (regs2 .di (by decide)).trans di1
  have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) (notAx : reg≠.ax) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (regs2 reg notAx).trans (regs1 reg notDi)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset).trans (words1 offset)
  exact ⟨middle,final,first,second,found31,arch1,arch2,.next run1 (.next run2 (.refl _)),.succ cpu1 (.succ cpu2 (.zero _)),
    .succ core1 (.succ core2 (.zero _)),.cpu cpu1 (.cpu cpu2 (.zero _ world)),ip2,di,ax2,regs,memory2.trans memory1,
    segments2.trans segments1,resources2,token2,words,queue2,cursor2,ready1.trans ready2,keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_entry_source_events
