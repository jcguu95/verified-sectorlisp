import SlispCompiler.Correctness.FullImageInternCountEntryDispatchSourceEvents
import SlispCompiler.Correctness.FullImageInternCmpsbNamesDispatchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Real count/setup and matching CMPSB branch to label33, without a machine
   success oracle. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_count_entry_matched_source_events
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
    (member : (candidate,token)∈records)
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (count : before.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1))
    (lengthBound : token.length+1<65536)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (matched : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 33=.ok matched ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution 8 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 matched ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 candidate ∧ final.bus.machine.arch.regs .cx=0 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.si → reg≠.di → reg≠.cx → reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch (BitVec.ofNat 16 scratch) limit reserve ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨append,compared,prefixEvents,_,prefixRun,prefixBios,prefixIp,prefixSi,prefixDi,prefixCx,prefixAx,prefixRegs,
    prefixMemory,prefixSegments,prefixResources,prefixScan,prefixToken,prefixWords,prefixQuiet,prefixKeyboard⟩ :=
    fullCompile_intern_count_entry_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry
      tokenRep queue cursor scan (Or.inr ⟨token,member⟩) source destination count platform ready
  have notTerminal : ¬candidate=finish := by have bound := (SectorLisp.X86.symbol_scan_record_bounds scan.chain member).2;omega
  have compareEntry : compared.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) := by simpa only [ite_eq_right notTerminal] using prefixIp
  obtain ⟨matched,cmpsb,branched,final,compareEvents,branchEvent,jumpEvents,consumed,matchedFound,_,_,lastRun,_,_,lastBios,
    lastIp,_,_,lastCx,_,_,_,same,_,lastRegs,lastMemory,lastSegments,lastResources,lastToken,lastWords,lastQuiet,lastKeyboard⟩ :=
    fullCompile_intern_cmpsb_names_dispatch_source_events world profiles haltProfile waitProfile compiled prefixResources prefixKeyboard
      found compareEntry prefixToken prefixQuiet.queue (prefixQuiet.cursor.trans compareEntry) (prefixScan.names candidate token member).1
      prefixSi prefixDi prefixResources.extra_eq_data lengthBound prefixCx platform prefixQuiet.toNativeReady.at_final
  have used : consumed=token.length+1 := same rfl
  have regs (reg : SectorLisp.X86.Reg) (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) (notAx : reg≠.ax) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (lastRegs reg notSi notDi notCx).trans (prefixRegs reg notCx notAx)
  have memory := lastMemory.trans prefixMemory
  have segments := lastSegments.trans prefixSegments
  have bios := SectorLisp.X86.bios_execution_append prefixBios lastBios
  simp only [List.nil_append] at bios
  exact ⟨matched,final,prefixEvents++(compareEvents++([branchEvent]++jumpEvents)),matchedFound,
    RunControl.steps_trans prefixRun lastRun,bios,by simpa only [ite_true] using lastIp,
    (lastRegs .ax (by decide) (by decide) (by decide)).trans prefixAx,by simpa [used] using lastCx,
    regs,memory,segments,lastResources,SectorLisp.X86.symbol_scan_frame scan (by intro offset inside;rw [memory,segments]),
    lastToken,fun offset => (lastWords offset).trans (prefixWords offset),
    (prefixQuiet.toNativeReady.trans lastQuiet.toNativeReady).fresh lastQuiet.queue lastQuiet.cursor,lastKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_count_entry_matched_source_events
