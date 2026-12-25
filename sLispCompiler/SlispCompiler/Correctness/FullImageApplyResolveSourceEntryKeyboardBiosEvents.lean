import SlispCompiler.Correctness.FullImageResolveAssociationKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyDispatchCallerCpuEvents
import SlispCompiler.Correctness.FullImageBuiltinLimitResolveBiosEvents
import SectorLisp.X86.ResolveDispatch
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual operator dispatch334/336/251/254, resolver329/330/374 and POP333.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_resolve_source_entry_keyboard_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve symbol : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (source : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {keyboardCursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (floor : 4100≤512+reserve) (covered : 4≤reserve)
    (entry : before.bus.machine.arch.ip=334)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.atom symbol))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4*misses+15) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4*misses+15) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=334 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨dispatchEvents,dispatchRun,dispatchCpu,dispatchArch,dispatchCommon,dispatchIP,dispatchFrame,dispatchQuiet⟩ :=
    fullCompile_apply_dispatch2_caller_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry functionWord platform quiet
  let dispatched := fullImageApplyDispatch2Returned auxiliary profiles before
  have bounded : symbol<32768 := functionBound
  have small : (SectorLisp.X86.encodePtr (.atom symbol)).toNat<32768 := by
    simp only [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat];omega
  have firstIP : dispatched.bus.machine.arch.ip=251 := by simpa only [small,ite_true] using dispatchIP
  have firstWord : dispatched.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun dispatchFrame.registers .ax).trans functionWord
  have firstData : DataBytesLoaded image dispatched.bus.machine.arch := by intro i byte member;rw [dispatchFrame.memory];exact data i byte member
  have firstKeyboard := keyboard.memory_frame dispatchFrame.memory
  have firstStub := stub.memory_frame dispatchFrame.memory
  obtain ⟨resolved,headerEvents,headerRun,headerCpu,headerCore,headerBios,headerArch,headerIP,headerCommon,headerData,headerWords,headerQuiet⟩ :=
    fullCompile_builtin_limit_resolve_bios_events world profiles haltProfile waitProfile compiled dispatchCommon firstData firstIP platform {dispatchQuiet with inputs:=rfl}
  have headerFrame : SectorLisp.X86.PairlisControlFrame dispatched.bus.machine.arch resolved.bus.machine.arch := by
    rw [headerArch];exact SectorLisp.X86.resolve_builtin_control_frame _
  have resolvedIP : resolved.bus.machine.arch.ip=329 := by
    rw [headerArch];exact (SectorLisp.X86.resolve_builtin_dispatch_ips firstWord ((AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind) bounded firstIP).2
  have resolvedWord : resolved.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun headerFrame.registers .ax).trans firstWord
  have resolvedUpper : (resolved.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [headerFrame.registers,dispatchFrame.registers];exact upper
  have resolvedStub := firstStub.memory_frame headerFrame.memory
  have resolvedKeyboard := firstKeyboard.memory_frame headerFrame.memory
  obtain ⟨final,misses,lookupEvents,lookupRun,lookupCore,lookupBios,finalIP,resultWord,resultBound,finalSI,finalSP,common,loaded,finalStub,lookupWords,lookupQuiet,lookupKeyboard⟩ :=
    fullCompile_resolve_association_keyboard_bios_events world profiles haltProfile waitProfile compiled source headerCommon headerData resolvedStub resolvedKeyboard floor covered
      resolvedIP functionBound resolvedWord resolvedUpper platform {headerQuiet with inputs:=rfl}
  have prefixCore := fullImageGcArchitectureCore_steps_trans (SectorLisp.X86.ArchitectureCore.base_steps_lift dispatchCpu) headerCore
  have prefixBios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_base_steps dispatchCpu world) headerBios
  have completeCore := fullImageGcArchitectureCore_steps_trans prefixCore lookupCore
  have completeBios := SectorLisp.X86.bios_execution_append prefixBios lookupBios
  have count : 2+2+(4*misses+11)=4*misses+15 := by omega
  rw [count] at completeCore completeBios
  have ready := (dispatchQuiet.toNativeReady.trans headerQuiet.toNativeReady).trans lookupQuiet.toNativeReady
  refine ⟨final,misses,_,RunControl.steps_trans (RunControl.steps_trans dispatchRun headerRun) lookupRun,completeCore,completeBios,
    finalIP,resultWord,resultBound,?_,?_,common,loaded,finalStub,?_,ready.fresh lookupQuiet.queue lookupQuiet.cursor,lookupKeyboard⟩
  · rw [finalSI,headerFrame.registers,dispatchFrame.registers]
  · rw [finalSP,headerFrame.registers,dispatchFrame.registers]
  · intro offset above bounded
    have initialSP : resolved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [headerFrame.registers,dispatchFrame.registers]
    have headerWord : SectorLisp.X86.loadWord resolved.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
      exact (headerWords offset).trans (by unfold SectorLisp.X86.loadWord;rw [dispatchFrame.memory,dispatchFrame.segments])
    exact (lookupWords offset (by rw [initialSP];exact above) bounded).trans headerWord
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_resolve_source_entry_keyboard_bios_events
