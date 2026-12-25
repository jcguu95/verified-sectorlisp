import SlispCompiler.Correctness.FullImageInternFiniteScanInitialSourceEvents
import SlispCompiler.Correctness.FullImageInternScanReturnSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- A finite nonzero suffix and its NUL give an actual source execution.
Aided by Muse Spark and Codex. -/
private theorem scanRuntimeAppend {n m : Nat} {a b c : SectorLisp.X86.State}
    (first : SectorLisp.X86.RuntimeCore.Steps n a b) (second : SectorLisp.X86.RuntimeCore.Steps m b c) :
    SectorLisp.X86.RuntimeCore.Steps (n+m) a c := by
  induction first with
  | zero => simpa using second
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using SectorLisp.X86.RuntimeCore.Steps.succ step (ih second)
private theorem scanArchitectureAppend {n m : Nat} {a b c : SectorLisp.X86.State}
    (first : SectorLisp.X86.ArchitectureCore.Steps n a b) (second : SectorLisp.X86.ArchitectureCore.Steps m b c) :
    SectorLisp.X86.ArchitectureCore.Steps (n+m) a c := by
  induction first with
  | zero => simpa using second
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using SectorLisp.X86.ArchitectureCore.Steps.succ step (ih second)
theorem fullCompile_intern_finite_scan_return_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {target scratch limit reserve : Nat} {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 30=.ok target)
    (platform : environment.platform=OperandBus.ramPlatform) (n : Nat)
    (before : InputControl.State Memory)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if target%2=0 then [0xae] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)))
    (accumulator : before.bus.machine.arch.regs .ax=0)
    (ready : FullImageNativeEventReady before before)
    (nonzero : ∀ i : Nat,i<n → before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .es)
        (before.bus.machine.arch.regs .di+BitVec.ofNat 16 i))≠0)
    (nul : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .es)
        (before.bus.machine.arch.regs .di+BitVec.ofNat 16 n))=0) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (3*(n+1)+1) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (3*(n+1)+1) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (3*(n+1)+1) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+BitVec.ofNat 16 (n+1) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,scanEvents,scanRun,scanCpu,scanCore,scanBios,scanIp,di,regs,memory,segments,resources,tokenMid,words,quiet,keyboardMid⟩ :=
    fullCompile_intern_finite_scan_initial_source_events world profiles haltProfile waitProfile compiled found platform n before pre keyboard
      entry tokenRep queue cursor accumulator ready nonzero nul
  obtain ⟨final,jumpEvents,jumpRun,jumpCpu,jumpCore,jumpBios,finalIp,frame,finalResources,finalToken,finalWords,finalQuiet,finalKeyboard⟩ :=
    fullCompile_intern_scan_return_source_events world profiles haltProfile waitProfile compiled resources keyboardMid found scanIp tokenMid
      quiet.queue (quiet.cursor.trans scanIp) platform
      (show FullImageNativeEventReady middle middle from {quiet.toNativeReady with inputs:=rfl})
  have bios := SectorLisp.X86.bios_execution_append scanBios jumpBios
  simp only [List.nil_append] at bios
  have combinedQuiet := (quiet.toNativeReady.trans finalQuiet.toNativeReady).fresh finalQuiet.queue finalQuiet.cursor
  exact ⟨final,scanEvents++jumpEvents,RunControl.steps_trans scanRun jumpRun,scanRuntimeAppend scanCpu jumpCpu,
    scanArchitectureAppend scanCore jumpCore,bios,finalIp,(congrFun frame.regs .di).trans di,
    fun reg notDi => (congrFun frame.regs reg).trans (regs reg notDi),frame.memory.trans memory,frame.segments.trans segments,
    finalResources,finalToken,fun offset => (finalWords offset).trans (words offset),combinedQuiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_finite_scan_return_source_events
