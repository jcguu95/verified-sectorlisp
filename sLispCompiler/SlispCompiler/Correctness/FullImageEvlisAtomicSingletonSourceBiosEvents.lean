import SlispCompiler.Correctness.FullImageEvlisAtomicHeadEmptyTailBiosEvents
import SlispCompiler.Correctness.FullImageEvlisConsPopBiosEvents
import SlispCompiler.Correctness.FullImageNativeCons14SourceBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual full-image finite atom Eval, NIL tail and patched native allocation
construct the singleton Evlis source rule and return to its real original
caller. Resource/capacity premises are explicit; no callee history is assumed. -/
theorem fullCompile_evlis_atomic_singleton_source_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve symbol : Nat} {localEnvironment items headValue : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (covered : 6+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (cell : AssemblyLisp.fetch semantic.eval items=some (.atom symbol,.atom 0))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items) (nonNil : items≠.atom 0)
    (source : AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment output headValue observations)
    (capacity : semantic.eval.data.next+1<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final headCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (27+headCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (27+headCount) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      output=semantic ∧ observations=[] ∧
      AssemblyConcrete.Evlis reader printer semantic items localEnvironment (AssemblyConcrete.runtimeAlloc output headValue (.atom 0)) (.cell output.eval.data.next) observations ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc output headValue (.atom 0)) final.bus.machine.arch limit (childReserve+4) localEnvironment ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell output.eval.data.next) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headCount,headEvents,headRun,headCore,headBios,outputEq,obsEq,tailSource,headIP,headAX,headSP,savedHead,headBound,headUpper,headCommon,headData,headWords,headQuiet⟩ :=
    fullCompile_evlis_atomic_head_empty_tail_bios_events (childReserve:=childReserve) biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled pre data entry
      covered nativeReserve cell itemsWord itemsBound nonNil source platform quiet
  obtain ⟨popEvent,popRun,popCore,popBios,popCommon,popData,popWords,popQuiet⟩ :=
    fullCompile_evlis_cons_pop_bios_events biosWorld profiles haltProfile waitProfile compiled headCommon headData headIP headUpper platform {headQuiet with inputs:=rfl}
  let popped := fullImageFreshPopDiReturned profiles middle
  have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    change middle.bus.machine.arch.regs .sp+2=before.bus.machine.arch.regs .sp
    rw [headSP];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have popIP : popped.bus.machine.arch.ip=240 := by change middle.bus.machine.arch.ip+1=240;rw [headIP];rfl
  have popDI : popped.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr headValue := savedHead
  have popAX : popped.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) := headAX
  have nilBound : SectorLisp.X86.PtrInHeap output.eval.data.next (.atom 0) := by change 0<32768;decide
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastCommon,lastIP,lastAX,lastDI,lastSI,lastSP,lastData,lastWords,lastQuiet⟩ :=
    fullCompile_native_cons14_source_bios_events (before:=popped) biosWorld profiles haltProfile waitProfile compiled popCommon popData popIP
      (by omega) (by rw [outputEq];exact capacity) (by rw [outputEq];exact staticBound) popDI popAX headBound nilBound
      (by rw [popSP];exact upper) platform {popQuiet with inputs:=rfl}
  have wholeSource : AssemblyConcrete.Evlis reader printer semantic items localEnvironment (AssemblyConcrete.runtimeAlloc output headValue (.atom 0)) (.cell output.eval.data.next) observations := by
    simpa only [List.append_nil] using AssemblyConcrete.Evlis.cons nonNil cell source tailSource
  have outIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [lastIP,popSP]
    exact (popWords _).trans (headWords _ (Nat.le_refl _) pre.room.upper)
  have outSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [lastSP,popSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (lastWords offset bounded).trans ((popWords offset).trans (headWords offset above bounded))
  have core : SectorLisp.X86.ArchitectureCore.Steps (27+headCount) before.bus.machine.arch final.bus.machine.arch := by
    have joined := fullImageGcArchitectureCore_steps_trans headCore (fullImageGcArchitectureCore_steps_trans (.succ popCore (.zero _)) lastCore)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  have bios : SectorLisp.X86.BiosExecution (27+headCount) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    have joined := SectorLisp.X86.bios_execution_append headBios (SectorLisp.X86.bios_execution_append popBios lastBios)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  exact ⟨final,headCount,_,RunControl.steps_trans headRun (RunControl.steps_trans (.next popRun (.refl _)) lastRun),core,bios,
    outputEq,obsEq,wholeSource,by simpa only [Nat.add_assoc,show 2+2=4 by rfl] using lastCommon,outIP,lastAX,outSP,lastData,callers,
    {lastQuiet with inputs:=lastQuiet.inputs.trans (popQuiet.inputs.trans headQuiet.inputs)}⟩
end SlispCompiler.Correctness
