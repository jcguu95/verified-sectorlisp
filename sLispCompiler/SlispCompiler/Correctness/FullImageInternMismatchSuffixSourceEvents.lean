import SlispCompiler.Correctness.FullImageInternRepresentedSuffixSourceEvents
import SlispCompiler.Correctness.FullImageInternScanEntrySourceEvents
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
theorem fullCompile_intern_mismatch_suffix_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {target scratch limit reserve offset current : Nat} {name : List Byte} {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 30=.ok target)
    (platform : environment.platform=OperandBus.ramPlatform)
    (before : InputControl.State Memory)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+26))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26))
    (ready : FullImageNativeEventReady before before)
    (represented : SectorLisp.X86.SymbolName before.bus.machine.arch offset name)
    (inside : current≤name.length)
    (destination : before.bus.machine.arch.regs .di-1=BitVec.ofNat 16 (offset+current))
    (segment : before.bus.machine.arch.segments .es=before.bus.machine.arch.segments .ds) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (2+(3*(name.length-current+1)+1)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (2+(3*(name.length-current+1)+1)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (2+(3*(name.length-current+1)+1)) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (offset+name.length+1) ∧ final.bus.machine.arch.regs .ax=0 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨decremented,middle,first,second,_,_,_,entryRun,entryCpu,entryCore,entryBios,entryIp,entryDi,entryAx,entryRegs,
    entryMemory,entrySegments,entryResources,entryToken,entryWords,entryQueue,entryCursor,entryReady,entryKeyboard⟩ :=
    fullCompile_intern_scan_entry_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  have middleName : SectorLisp.X86.SymbolName middle.bus.machine.arch offset name := by
    refine ⟨represented.bound,represented.nonzero,?_,?_⟩
    · intro i bound;rw [entryMemory,entrySegments];exact represented.bytes i bound
    · rw [entryMemory,entrySegments];exact represented.terminator
  have middleSegment : middle.bus.machine.arch.segments .es=middle.bus.machine.arch.segments .ds := by rw [entrySegments];exact segment
  obtain ⟨final,events,run,cpu,core,bios,ip,di,regs,memory,segments,resources,tokenPost,words,quiet,keyboardPost⟩ :=
    fullCompile_intern_represented_suffix_source_events world profiles haltProfile waitProfile compiled found platform middle entryResources entryKeyboard
      entryIp entryToken entryQueue entryCursor entryAx (show FullImageNativeEventReady middle middle from {entryReady with inputs:=rfl})
      middleName inside (entryDi.trans destination) middleSegment
  have combinedBios := SectorLisp.X86.bios_execution_append entryBios bios
  simp only [List.nil_append] at combinedBios
  have combinedQuiet := (entryReady.trans quiet.toNativeReady).fresh quiet.queue quiet.cursor
  exact ⟨final,[first,second]++events,RunControl.steps_trans entryRun run,scanRuntimeAppend entryCpu cpu,
    scanArchitectureAppend entryCore core,combinedBios,ip,di,(regs .ax (by decide)).trans entryAx,
    fun reg notDi notAx => (regs reg notDi).trans (entryRegs reg notDi notAx),memory.trans entryMemory,segments.trans entrySegments,
    resources,tokenPost,fun offset => (words offset).trans (entryWords offset),combinedQuiet,keyboardPost⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_mismatch_suffix_source_events
