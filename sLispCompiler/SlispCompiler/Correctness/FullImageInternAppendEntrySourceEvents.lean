import SlispCompiler.Correctness.FullImageInternAppendPushSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendMoveSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Two actual append32 instructions prepare ADD with the saved atom intact.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_entry_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve childReserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (highScratch : 32768≤scratch) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=[]) (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ middle final first second,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.mov (.reg .ax) (.reg .di)) 2
        (SectorLisp.X86.execute (.push (.reg .ax)) 1 before.bus.machine.arch) ∧
      middle=fullImageFreshPushAxReturned profiles before ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+3) ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠.ax → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=middle.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier (before.bus.machine.arch.regs .ax) limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x01] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+3+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,first,pushEq,pushRun,pushCpu,pushCore,_,pushArch,sp,pushRegs,pushSegments,pushFlags,pushResources,pushToken,pushWords,pushIp,pushQueue,pushCursor,pushReady,pushKeyboard⟩ :=
    fullCompile_intern_append_push_source_events world profiles haltProfile waitProfile compiled pre keyboard tokenRep highScratch covered found entry queue cursor platform ready
  obtain ⟨final,second,_,moveRun,moveCpu,moveCore,_,moveArch,moveIp,ax,moveRegs,memory,segments,flags,resources,tokenPost,moveWords,finalQueue,finalCursor,moveReady,finalKeyboard⟩ :=
    fullCompile_intern_append_move_source_events world profiles haltProfile waitProfile compiled pushResources pushKeyboard found pushIp pushToken pushQueue pushCursor platform pushReady.at_final
  have arch : final.bus.machine.arch=SectorLisp.X86.execute (.mov (.reg .ax) (.reg .di)) 2
      (SectorLisp.X86.execute (.push (.reg .ax)) 1 before.bus.machine.arch) := by rw [moveArch,pushArch];rfl
  have finalAx : final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di := ax.trans (pushRegs .di (by decide))
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := (moveRegs .sp (by decide)).trans sp
  have regs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) (notSp : reg≠.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (moveRegs reg notAx).trans (pushRegs reg notSp)
  have words (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (moveWords offset).trans (pushWords offset lo hi)
  exact ⟨middle,final,first,second,.next pushRun (.next moveRun (.refl _)),.succ pushCpu (.succ moveCpu (.zero _)),
    .succ pushCore (.succ moveCore (.zero _)),.cpu pushCpu (.cpu moveCpu (.zero _ world)),arch,pushEq,
    by simpa only [show target+1+2=target+3 by omega] using moveIp,finalAx,finalSp,regs,memory,segments.trans pushSegments,flags.trans pushFlags,
    resources,tokenPost,words,finalQueue,by simpa only [show target+1+2=target+3 by omega] using finalCursor,pushReady.trans moveReady,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_entry_source_events
