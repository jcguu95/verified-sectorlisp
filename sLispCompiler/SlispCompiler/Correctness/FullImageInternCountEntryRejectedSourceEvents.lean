import SlispCompiler.Correctness.FullImageInternCountEntryDispatchSourceEvents
import SlispCompiler.Correctness.FullImageInternNamedMismatchNextCandidateSourceEvents
import SlispCompiler.Correctness.FullImageInternSearchReloadSavedSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Every represented rejected candidate reaches the next count entry by actual
   events, retaining the complete RAM namespace. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_count_entry_rejected_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve start finish candidate : Nat}
    {records : List (Nat × List Byte)} {token candidateName : List Byte} {keyboardCursor : Word}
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
    (member : (candidate,candidateName)∈records)
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (count : before.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1))
    (lengthBound : token.length+1<65536) (mismatch : token≠candidateName)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (consumed : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      0<consumed ∧ consumed≤token.length+1 ∧ consumed≤candidateName.length+1 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution (5+(3+(2+(3*(candidateName.length-(consumed-1)+1)+1)))+2)
        before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+2) ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (candidate+candidateName.length+1) ∧
      final.bus.machine.arch.regs .ax=0 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.si → reg≠.di → reg≠.cx → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch (BitVec.ofNat 16 scratch) limit reserve ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨append,compared,prefixEvents,_,prefixRun,prefixBios,prefixIp,prefixSi,prefixDi,prefixCx,_,prefixRegs,
    prefixMemory,prefixSegments,prefixResources,prefixScan,prefixToken,prefixWords,prefixQuiet,prefixKeyboard⟩ :=
    fullCompile_intern_count_entry_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry
      tokenRep queue cursor scan (Or.inr ⟨candidateName,member⟩) source destination count platform ready
  have notTerminal : ¬candidate=finish := by have bound := (SectorLisp.X86.symbol_scan_record_bounds scan.chain member).2;omega
  have compareEntry : compared.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) := by simpa only [ite_eq_right notTerminal] using prefixIp
  obtain ⟨consumed,rejected,mismatchEvents,positive,consumedBound,candidateBound,mismatchRun,_,_,mismatchBios,mismatchIp,mismatchDi,
    mismatchAx,_,_,mismatchRegs,mismatchMemory,mismatchSegments,mismatchResources,mismatchToken,mismatchWords,mismatchQuiet,mismatchKeyboard⟩ :=
    fullCompile_intern_named_mismatch_next_candidate_source_events world profiles haltProfile waitProfile compiled prefixResources
      prefixKeyboard found compareEntry prefixToken prefixQuiet.queue (prefixQuiet.cursor.trans compareEntry)
      (prefixScan.names candidate candidateName member).1 prefixSi prefixDi prefixResources.extra_eq_data lengthBound prefixCx
      platform prefixQuiet.toNativeReady.at_final mismatch
  obtain ⟨middle,final,popEvent,pushEvent,_,_,reloadRun,_,_,reloadBios,arch,memory,segments,_,sp,si,ip,
    resources,finalReady,finalQueue,finalCursor⟩ :=
    fullCompile_intern_search_fresh_reload_saved_source_events world profiles haltProfile waitProfile compiled mismatchResources
      found mismatchIp mismatchQuiet.queue (mismatchQuiet.cursor.trans mismatchIp) platform mismatchQuiet.toNativeReady.at_final
  have reloadRegs := (fullImage_intern_reload_frame rejected.bus.machine.arch).2.2.2.2.2
  have finalDi : final.bus.machine.arch.regs .di=BitVec.ofNat 16 (candidate+candidateName.length+1) := by
    rw [arch];exact (reloadRegs .di (by decide)).trans mismatchDi
  have finalAx : final.bus.machine.arch.regs .ax=0 := by rw [arch];exact (reloadRegs .ax (by decide)).trans mismatchAx
  have regs (reg : SectorLisp.X86.Reg) (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) (notAx : reg≠.ax) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];exact (reloadRegs reg notSi).trans ((mismatchRegs reg notSi notDi notCx notAx).trans (prefixRegs reg notCx notAx))
  have finalMemory := memory.trans (mismatchMemory.trans prefixMemory)
  have finalSegments := segments.trans (mismatchSegments.trans prefixSegments)
  have finalToken : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [finalMemory,finalSegments];exact tokenRep.bytes i inside
    · rw [finalMemory,finalSegments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [finalMemory,finalSegments]
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append prefixBios mismatchBios) reloadBios
  simp only [List.nil_append] at bios
  exact ⟨consumed,final,(prefixEvents++mismatchEvents)++[popEvent,pushEvent],positive,consumedBound,candidateBound,
    RunControl.steps_trans (RunControl.steps_trans prefixRun mismatchRun) reloadRun,bios,
    by rw [ip,mismatchIp];simp [BitVec.ofNat_add],si.trans mismatchResources.saved,finalDi,finalAx,regs,
    finalMemory,finalSegments,resources,SectorLisp.X86.symbol_scan_frame scan (by intro offset inside;rw [finalMemory,finalSegments]),
    finalToken,words,(prefixQuiet.toNativeReady.trans mismatchQuiet.toNativeReady).trans finalReady,finalQueue,finalCursor,
    keyboard.memory_frame finalMemory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_count_entry_rejected_source_events
