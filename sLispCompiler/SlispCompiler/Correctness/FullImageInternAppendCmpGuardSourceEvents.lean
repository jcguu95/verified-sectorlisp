import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
import SlispCompiler.Correctness.FullImageInternAppendCmpSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendAboveBranchSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendAboveJumpLoaded
import SlispCompiler.Correctness.FullImageInternJumpAppendResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 3000000
/- Source room constructs actual CMP/JA/E9 success, reaching POPAX without history.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_cmp_guard_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+13))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (sum : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1))
    (room : semantic.finish+token.length+1≤image.layout.symbolLimit)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+13))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+24) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,cmpEvent,_,cmpRun,cmpCpu,cmpCore,_,cmpIp,notAbove,cmpRegs,cmpMemory,cmpSegments,
    cmpResources,cmpToken,cmpWords,cmpQueue,cmpCursor,cmpReady,cmpKeyboard⟩ :=
    fullCompile_intern_append_cmp_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep sum room queue cursor platform ready
  obtain ⟨branched,branchEvent,_,branchRun,branchCpu,branchCore,_,_,branchIp,branchRegs,branchMemory,branchSegments,branchFlags,
    branchResources,branchToken,branchWords,branchQueue,branchCursor,branchReady,branchKeyboard⟩ :=
    fullCompile_intern_append_above_branch_source_events world profiles haltProfile waitProfile compiled cmpResources cmpKeyboard found cmpIp cmpToken notAbove cmpQueue cmpCursor platform cmpReady.at_final
  obtain ⟨bound,loaded⟩ := fullCompile_intern_append_above_jump_loaded (st:=branched.bus.machine.arch) compiled branchResources.projection.nativeCode found
  let queued : Bool := decide (target%2≠0)
  have jumpQueue : branched.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using branchQueue
  have jumpCursor : branched.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using branchCursor
  have oddQueued : queued=true → (target+18)%2=1 := by intro h;have odd : target%2≠0 := of_decide_eq_true h;omega
  obtain ⟨final,jumpEvents,jumpRun,jumpCpu,jumpCore,_,jumpIp,frame,finalResources,finalToken,jumpQuiet,finalKeyboard⟩ :=
    fullImage_intern_jump_append_resources queued world profiles haltProfile waitProfile compiled branchResources branchKeyboard branchToken loaded
      (by omega) branchIp jumpQueue jumpCursor oddQueued platform branchReady.at_final
  have finalRegs := frame.regs.trans (branchRegs.trans cmpRegs)
  have finalAx := (congrFun finalRegs .ax).trans sum
  have finalAbove : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false := by
    rw [frame.flags,branchFlags];exact notAbove
  have words (offset : Word) := (frame.stackWord offset).trans ((branchWords offset).trans (cmpWords offset))
  have finalQuiet := (cmpReady.trans (branchReady.trans jumpQuiet.toNativeReady)).fresh jumpQuiet.queue jumpQuiet.cursor
  exact ⟨final,_,RunControl.steps_trans (.next cmpRun (.next branchRun (.refl _))) jumpRun,
    .succ cmpCpu (.succ branchCpu jumpCpu),.succ cmpCore (.succ branchCore jumpCore),
    .cpu cmpCpu (.cpu branchCpu (SectorLisp.X86.bios_execution_base_steps jumpCpu world)),jumpIp,finalAx,finalAbove,finalRegs,
    frame.memory.trans (branchMemory.trans cmpMemory),frame.segments.trans (branchSegments.trans cmpSegments),finalResources,finalToken,words,finalQuiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_cmp_guard_source_events
