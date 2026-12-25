import SlispCompiler.Correctness.FullImageInternCmpsbNamesDispatchSourceEvents
import SlispCompiler.Correctness.FullImageInternMismatchSuffixSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- An actual named CMPSB mismatch constructs the entire suffix scan and reaches
   the next candidate. No successful continuation trace is an assumption.
   Aided by Muse Spark and Codex. -/
private theorem mismatchRuntimeAppend {n m : Nat} {a b c : SectorLisp.X86.State}
    (first : SectorLisp.X86.RuntimeCore.Steps n a b) (second : SectorLisp.X86.RuntimeCore.Steps m b c) :
    SectorLisp.X86.RuntimeCore.Steps (n+m) a c := by
  induction first with
  | zero => simpa using second
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using SectorLisp.X86.RuntimeCore.Steps.succ step (ih second)
private theorem mismatchArchitectureAppend {n m : Nat} {a b c : SectorLisp.X86.State}
    (first : SectorLisp.X86.ArchitectureCore.Steps n a b) (second : SectorLisp.X86.ArchitectureCore.Steps m b c) :
    SectorLisp.X86.ArchitectureCore.Steps (n+m) a c := by
  induction first with
  | zero => simpa using second
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using SectorLisp.X86.ArchitectureCore.Steps.succ step (ih second)
theorem fullCompile_intern_named_mismatch_next_candidate_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {candidate : Nat} {candidateName : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+16))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16))
    (nameRep : SectorLisp.X86.SymbolName before.bus.machine.arch candidate candidateName)
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (es : before.bus.machine.arch.segments .es=before.bus.machine.arch.segments .ds)
    (countBound : token.length+1<65536)
    (counter : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before)
    (mismatch : token≠candidateName) :
    ∃ (consumed : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      0<consumed ∧ consumed≤token.length+1 ∧ consumed≤candidateName.length+1 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (3+(2+(3*(candidateName.length-(consumed-1)+1)+1))) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (3+(2+(3*(candidateName.length-(consumed-1)+1)+1))) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (3+(2+(3*(candidateName.length-(consumed-1)+1)+1))) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (candidate+candidateName.length+1) ∧
      final.bus.machine.arch.regs .ax=0 ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1-consumed) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+BitVec.ofNat 16 consumed ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.si → reg≠.di → reg≠.cx → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨next,compared,branched,dispatched,compareEvents,branchEvent,jumpEvents,consumed,nextFound,compareArch,branchState,
    dispatchRun,dispatchCpu,dispatchCore,dispatchBios,dispatchIp,positive,consumedBound,cx,si,di,zero,matched,mismatched,
    dispatchRegs,dispatchMemory,dispatchSegments,dispatchResources,dispatchToken,dispatchWords,dispatchQuiet,dispatchKeyboard⟩ :=
    fullCompile_intern_cmpsb_names_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard found
      entry tokenRep queue cursor nameRep source destination es countBound counter platform ready
  have candidateBound := mismatched mismatch
  have inside : consumed-1≤candidateName.length := by omega
  have scanEntry : dispatched.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) := by simpa only [ite_eq_right mismatch] using dispatchIp
  have scanCursor : dispatched.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26) := dispatchQuiet.cursor.trans scanEntry
  have scanName : SectorLisp.X86.SymbolName dispatched.bus.machine.arch candidate candidateName := by
    refine ⟨nameRep.bound,nameRep.nonzero,?_,?_⟩
    · intro i bound;rw [dispatchMemory,dispatchSegments];exact nameRep.bytes i bound
    · rw [dispatchMemory,dispatchSegments];exact nameRep.terminator
  have scanSegment : dispatched.bus.machine.arch.segments .es=dispatched.bus.machine.arch.segments .ds := by rw [dispatchSegments];exact es
  have scanDestination : dispatched.bus.machine.arch.regs .di-1=BitVec.ofNat 16 (candidate+(consumed-1)) := by
    rw [di,destination]
    have combined : BitVec.ofNat 16 candidate+BitVec.ofNat 16 consumed =
        BitVec.ofNat 16 (candidate+(consumed-1))+1 := by
      rw [BitVec.ofNat_add_ofNat]
      calc
        BitVec.ofNat 16 (candidate+consumed) = BitVec.ofNat 16 ((candidate+(consumed-1))+1) := by
          congr 1;omega
        _ = BitVec.ofNat 16 (candidate+(consumed-1))+1 := by
          simpa using (BitVec.ofNat_add_ofNat (n:=16) (candidate+(consumed-1)) 1).symm
    rw [combined]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨final,scanEvents,scanRun,scanCpu,scanCore,scanBios,finalIp,finalDi,finalAx,scanRegs,scanMemory,scanSegments,
    finalResources,finalToken,scanWords,scanQuiet,finalKeyboard⟩ :=
    fullCompile_intern_mismatch_suffix_source_events world profiles haltProfile waitProfile compiled found platform dispatched
      dispatchResources dispatchKeyboard scanEntry dispatchToken dispatchQuiet.queue scanCursor
      (show FullImageNativeEventReady dispatched dispatched from {dispatchQuiet.toNativeReady with inputs:=rfl})
      scanName inside scanDestination scanSegment
  have combinedBios := SectorLisp.X86.bios_execution_append dispatchBios scanBios
  simp only [List.nil_append] at combinedBios
  have combinedQuiet := (dispatchQuiet.toNativeReady.trans scanQuiet.toNativeReady).fresh scanQuiet.queue scanQuiet.cursor
  exact ⟨consumed,final,(compareEvents++([branchEvent]++jumpEvents))++scanEvents,positive,consumedBound,candidateBound,
    RunControl.steps_trans dispatchRun scanRun,mismatchRuntimeAppend dispatchCpu scanCpu,mismatchArchitectureAppend dispatchCore scanCore,
    combinedBios,finalIp,finalDi,finalAx,(scanRegs .cx (by decide) (by decide)).trans cx,
    (scanRegs .si (by decide) (by decide)).trans si,
    fun reg notSi notDi notCx notAx => (scanRegs reg notDi notAx).trans (dispatchRegs reg notSi notDi notCx),
    scanMemory.trans dispatchMemory,scanSegments.trans dispatchSegments,finalResources,finalToken,
    fun offset => (scanWords offset).trans (dispatchWords offset),combinedQuiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_named_mismatch_next_candidate_source_events
