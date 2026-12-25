import SlispCompiler.Correctness.FullImageInternCandidateMoveSourceEvents
import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Two actual compiler moves initialize the count and candidate without
changing the saved-frontier contract. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_candidate_count_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+2))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (middle final : InputControl.State Memory) (first second : RunControl.Event),
      middle.bus.machine.arch=fullImageInternCandidateMoveArch .count before.bus.machine.arch ∧
      final.bus.machine.arch=fullImageInternCandidateMoveArch .candidate middle.bus.machine.arch ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+6) ∧
      final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di ∧
      (∀ reg,reg≠.cx → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x38]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,first,_,run1,cpu1,core1,_,arch1,ip1,cx1,regs1,memory1,segments1,flags1,resources1,token1,words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_intern_candidate_move_source_events .count world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  have middleIp : middle.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) := by
    simpa [FullImageInternCandidateMoveKind.offset,Nat.add_assoc] using ip1
  have middleQueue : middle.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) := queue1
  have middleCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) := by
    simpa [FullImageInternCandidateMoveKind.offset,Nat.add_assoc] using cursor1
  obtain ⟨final,second,_,run2,cpu2,core2,_,arch2,ip2,ax2,regs2,memory2,segments2,flags2,resources2,token2,words2,queue2,cursor2,ready2,keyboard2⟩ :=
    fullCompile_intern_candidate_move_source_events .candidate world profiles haltProfile waitProfile compiled resources1 keyboard1 found
      middleIp token1 middleQueue middleCursor platform ready1.at_final
  have cx : final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .bp :=
    (regs2 .cx (by decide)).trans cx1
  have ax : final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di :=
    ax2.trans (regs1 .di (by decide))
  have regs (reg : SectorLisp.X86.Reg) (notCx : reg≠.cx) (notAx : reg≠.ax) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (regs2 reg notAx).trans (regs1 reg notCx)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset).trans (words1 offset)
  exact ⟨middle,final,first,second,arch1,arch2,
    .next run1 (.next run2 (.refl _)),.succ cpu1 (.succ cpu2 (.zero _)),.succ core1 (.succ core2 (.zero _)),
    .cpu cpu1 (.cpu cpu2 (.zero _ world)),by simpa [FullImageInternCandidateMoveKind.offset,Nat.add_assoc] using ip2,
    cx,ax,regs,memory2.trans memory1,segments2.trans segments1,flags2.trans flags1,resources2,token2,words,queue2,
    by simpa [FullImageInternCandidateMoveKind.offset,Nat.add_assoc] using cursor2,ready1.trans ready2,keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_candidate_count_source_events
