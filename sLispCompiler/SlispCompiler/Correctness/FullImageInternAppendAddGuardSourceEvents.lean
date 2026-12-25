import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
import SlispCompiler.Correctness.FullImageInternAppendAddSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendCarryBranchSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendCarryJumpLoaded
import SlispCompiler.Correctness.FullImageInternJumpAppendResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 3000000
/- Source room constructs actual ADD/JB/E9 success, reaching CMP without history.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_add_guard_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+3))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (left : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 semantic.finish)
    (count : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (room : semantic.finish+token.length+1≤image.layout.symbolLimit)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x01] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+3+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+13) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧
      final.bus.machine.arch.flags.carry=false ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨added,addEvent,_,addRun,addCpu,addCore,_,_,addIp,addAx,noCarry,addRegs,addMemory,addSegments,
    addResources,addToken,addWords,addQueue,addCursor,addReady,addKeyboard⟩ :=
    fullCompile_intern_append_add_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep left count room queue cursor platform ready
  have carryFalse : added.bus.machine.arch.flags.carry=false := noCarry
  obtain ⟨branched,branchEvent,_,branchRun,branchCpu,branchCore,_,_,branchIp,branchRegs,branchMemory,branchSegments,branchFlags,
    branchResources,branchToken,branchWords,branchQueue,branchCursor,branchReady,branchKeyboard⟩ :=
    fullCompile_intern_append_carry_branch_source_events world profiles haltProfile waitProfile compiled addResources addKeyboard found addIp addToken addQueue addCursor platform addReady.at_final
  obtain ⟨bound,loaded⟩ := fullCompile_intern_append_carry_jump_loaded (st:=branched.bus.machine.arch) compiled branchResources.projection.nativeCode found
  let queued : Bool := decide (target%2=0)
  have jumpEntry : branched.bus.machine.arch.ip=BitVec.ofNat 16 (target+7) := by simpa only [carryFalse,Bool.false_eq_true,ite_false] using branchIp
  have jumpQueue : branched.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
    by_cases even : target%2=0 <;> simpa [carryFalse,queued,even] using branchQueue
  have jumpCursor : branched.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+7+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [carryFalse,queued,even] using branchCursor
  have oddQueued : queued=true → (target+7)%2=1 := by intro h;have even : target%2=0 := of_decide_eq_true h;omega
  obtain ⟨final,jumpEvents,jumpRun,jumpCpu,jumpCore,_,jumpIp,frame,finalResources,finalToken,jumpQuiet,finalKeyboard⟩ :=
    fullImage_intern_jump_append_resources queued world profiles haltProfile waitProfile compiled branchResources branchKeyboard branchToken loaded
      (by omega) jumpEntry jumpQueue jumpCursor oddQueued platform branchReady.at_final
  have finalAx := (congrFun frame.regs .ax).trans ((congrFun branchRegs .ax).trans addAx)
  have finalCarry : final.bus.machine.arch.flags.carry=false :=
    (congrArg (fun f : Flags => f.carry) frame.flags).trans ((congrArg (fun f : Flags => f.carry) branchFlags).trans carryFalse)
  have regs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) := (congrFun frame.regs reg).trans ((congrFun branchRegs reg).trans (addRegs reg notAx))
  have words (offset : Word) := (frame.stackWord offset).trans ((branchWords offset).trans (addWords offset))
  have finalQuiet := (addReady.trans (branchReady.trans jumpQuiet.toNativeReady)).fresh jumpQuiet.queue jumpQuiet.cursor
  exact ⟨final,_,RunControl.steps_trans (.next addRun (.next branchRun (.refl _))) jumpRun,
    .succ addCpu (.succ branchCpu jumpCpu),.succ addCore (.succ branchCore jumpCore),
    .cpu addCpu (.cpu branchCpu (SectorLisp.X86.bios_execution_base_steps jumpCpu world)),jumpIp,finalAx,finalCarry,regs,
    frame.memory.trans (branchMemory.trans addMemory),frame.segments.trans (branchSegments.trans addSegments),finalResources,finalToken,words,finalQuiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_add_guard_source_events
