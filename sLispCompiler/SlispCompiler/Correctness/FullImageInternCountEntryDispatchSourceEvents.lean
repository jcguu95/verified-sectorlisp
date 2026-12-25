import SlispCompiler.Correctness.FullImageInternCandidateCountSourceEvents
import SlispCompiler.Correctness.FullImageInternCandidateRecordDispatchSourceEvents
import SlispCompiler.Correctness.FullImageInternSearchRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Real MOV/MOV/CMP/JE/E9 from any represented candidate count entry.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_count_entry_dispatch_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve start finish candidate : Nat}
    {records : List (Nat × List Byte)} {token : List Byte} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch (BitVec.ofNat 16 scratch) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+2))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)))
    (scan : SectorLisp.X86.SymbolScanRep before.bus.machine.arch start records finish)
    (valid : candidate=finish ∨ ∃ name,(candidate,name)∈records)
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (count : before.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (append : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 32=.ok append ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if candidate=finish then BitVec.ofNat 16 append else BitVec.ofNat 16 (target+16)) ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 candidate ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.cx → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch (BitVec.ofNat 16 scratch) limit reserve ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨counted,moved,first,second,_,_,countRun,_,_,countBios,countIp,countCx,countAx,countRegs,
    countMemory,countSegments,_,countResources,countToken,countWords,countQueue,countCursor,countReady,countKeyboard⟩ :=
    fullCompile_intern_candidate_count_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  have movedScan : SectorLisp.X86.SymbolScanRep moved.bus.machine.arch start records finish :=
    SectorLisp.X86.symbol_scan_frame scan (by intro offset inside;rw [countMemory,countSegments])
  have movedDi : moved.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate := (countRegs .di (by decide) (by decide)).trans destination
  obtain ⟨append,compared,branched,final,compareEvent,branchEvent,jumpEvents,appendFound,_,dispatchRun,_,_,dispatchBios,
    finalIp,finalScan,finalRegs,finalMemory,finalSegments,_,finalResources,finalToken,finalWords,quiet,finalKeyboard⟩ :=
    fullCompile_intern_candidate_record_dispatch_source_events world profiles haltProfile waitProfile compiled countResources countKeyboard
      found countIp countToken countQueue countCursor movedScan valid movedDi platform countReady.at_final
  have regs (reg : SectorLisp.X86.Reg) (notCx : reg≠.cx) (notAx : reg≠.ax) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (congrFun finalRegs reg).trans (countRegs reg notCx notAx)
  have combined := SectorLisp.X86.bios_execution_append countBios dispatchBios
  simp only [List.nil_append] at combined
  exact ⟨append,final,[first,second]++([compareEvent]++([branchEvent]++jumpEvents)),appendFound,
    RunControl.steps_trans countRun dispatchRun,combined,finalIp,(regs .si (by decide) (by decide)).trans source,
    (regs .di (by decide) (by decide)).trans destination,(congrFun finalRegs .cx).trans (countCx.trans count),
    (congrFun finalRegs .ax).trans (countAx.trans destination),regs,finalMemory.trans countMemory,
    finalSegments.trans countSegments,finalResources,finalScan,finalToken,
    fun offset => (finalWords offset).trans (countWords offset),
    (countReady.trans quiet.toNativeReady).fresh quiet.queue quiet.cursor,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_count_entry_dispatch_source_events
