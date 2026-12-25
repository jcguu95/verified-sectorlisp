import SlispCompiler.Correctness.FullImageInternFiniteScanSourceEvents
import SlispCompiler.Correctness.FullImageInternScanStepSourceEvents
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
theorem fullCompile_intern_finite_scan_initial_source_events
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
      SectorLisp.X86.RuntimeCore.Steps (3*(n+1)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (3*(n+1)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (3*(n+1)) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+38) ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+BitVec.ofNat 16 (n+1) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  cases n with
  | zero =>
    obtain ⟨next,scanned,branched,final,scanEvent,branchEvent,jumpEvents,_,_,_,_,run,cpu,core,bios,ip,di,regs,memory,segments,
      resources,tokenPost,words,quiet,keyboardPost⟩ :=
      fullCompile_intern_scan_step_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor accumulator platform ready
    have current : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0 := by simpa using nul
    exact ⟨final,_,run,by simpa using cpu,by simpa using core,by simpa using bios,by simpa [current] using ip,by simpa using di,
      regs,memory,segments,resources,tokenPost,words,quiet,keyboardPost⟩
  | succ n =>
    obtain ⟨next,scanned,branched,middle,scanEvent,branchEvent,jumpEvents,_,_,_,_,run,cpu,core,bios,ip,di,regs,memory,segments,
      resources,tokenMid,words,quiet,keyboardMid⟩ :=
      fullCompile_intern_scan_step_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor accumulator platform ready
    have current : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))≠0 := by
      simpa using nonzero 0 (by omega)
    have middleIp : middle.bus.machine.arch.ip=BitVec.ofNat 16 (target+29) := by simpa only [current,ite_false] using ip
    have middleCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29) := quiet.cursor.trans middleIp
    have middleAx : middle.bus.machine.arch.regs .ax=0 := (regs .ax (by decide)).trans accumulator
    have address (i : Nat) : middle.bus.machine.arch.regs .di+BitVec.ofNat 16 i=before.bus.machine.arch.regs .di+BitVec.ofNat 16 (i+1) := by
      rw [di];rw [BitVec.add_assoc]
      have sum : (1 : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (i+1) := by
        simpa [Nat.add_comm] using (BitVec.ofNat_add_ofNat 1 i : (BitVec.ofNat 16 1 : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (1+i))
      rw [sum]
    have middleNonzero (i : Nat) (inside : i<n) : middle.bus.machine.arch.memory
      (SectorLisp.X86.physical (middle.bus.machine.arch.segments .es) (middle.bus.machine.arch.regs .di+BitVec.ofNat 16 i))≠0 := by
      rw [memory,segments,address];exact nonzero (i+1) (by omega)
    have middleNul : middle.bus.machine.arch.memory
      (SectorLisp.X86.physical (middle.bus.machine.arch.segments .es) (middle.bus.machine.arch.regs .di+BitVec.ofNat 16 n))=0 := by
      rw [memory,segments,address];exact nul
    obtain ⟨final,events,restRun,restCpu,restCore,restBios,finalIp,finalDi,finalRegs,finalMemory,finalSegments,
      finalResources,finalToken,finalWords,finalQuiet,finalKeyboard⟩ :=
      fullCompile_intern_finite_scan_fresh_source_events world profiles haltProfile waitProfile compiled found platform n
        middle resources keyboardMid middleIp tokenMid quiet.queue middleCursor middleAx
        (show FullImageNativeEventReady middle middle from {quiet.toNativeReady with inputs:=rfl}) middleNonzero middleNul
    have combinedBios := SectorLisp.X86.bios_execution_append bios restBios
    simp only [List.nil_append] at combinedBios
    have finalDi' : final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+BitVec.ofNat 16 (n+1+1) := finalDi.trans (address (n+1))
    have combinedQuiet := (quiet.toNativeReady.trans finalQuiet.toNativeReady).fresh finalQuiet.queue finalQuiet.cursor
    have count : 3+3*(n+1)=3*(n+1+1) := by omega
    exact ⟨final,_,RunControl.steps_trans run restRun,
      by simpa only [count] using scanRuntimeAppend cpu restCpu,
      by simpa only [count] using scanArchitectureAppend core restCore,
      by simpa only [count] using combinedBios,
      finalIp,by simpa [Nat.add_assoc] using finalDi',fun reg notDi => (finalRegs reg notDi).trans (regs reg notDi),
      finalMemory.trans memory,finalSegments.trans segments,finalResources,finalToken,fun offset => (finalWords offset).trans (words offset),combinedQuiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_finite_scan_initial_source_events
