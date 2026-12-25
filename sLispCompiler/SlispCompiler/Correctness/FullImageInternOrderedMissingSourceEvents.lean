import SlispCompiler.Correctness.FullImageInternCountEntryRejectedSourceEvents
import SlispCompiler.Correctness.FullImageInternCountEntryDispatchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- Ordered absent-name search constructs a real trace to append32, including
   every rejected record. Appending and POP CX/RET are separate.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_ordered_missing_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve start finish : Nat}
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
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 start)
    (count : before.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1))
    (lengthBound : token.length+1<65536)
    (sourceResult : SectorLisp.X86.firstInitialName token records=none)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (append steps : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 32=.ok append ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 append ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 finish ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 finish ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch (BitVec.ofNat 16 scratch) limit reserve ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  induction records generalizing before start with
  | nil =>
    have terminal : start=finish := by simpa only [SectorLisp.X86.initialSymbolChain,beq_iff_eq] using scan.chain
    obtain ⟨append,final,events,appendFound,run,bios,ip,si,di,cx,ax,regs,memory,segments,resources,finalScan,finalToken,words,quiet,finalKeyboard⟩ :=
      fullCompile_intern_count_entry_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep
        queue cursor scan (Or.inl terminal) source destination count platform ready
    exact ⟨append,5,final,events,appendFound,run,bios,by simpa only [ite_eq_left terminal] using ip,si,
      by simpa only [terminal] using di,cx,by simpa only [terminal] using ax,
      regs .bp (by decide) (by decide),regs .dx (by decide) (by decide),regs .sp (by decide) (by decide),
      memory,segments,resources,finalScan,finalToken,words,quiet,finalKeyboard⟩
  | cons head rest ih =>
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ SectorLisp.X86.initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [SectorLisp.X86.initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have member : (offset,name)∈(offset,name)::rest := by simp
    have offsetDi : before.bus.machine.arch.regs .di=BitVec.ofNat 16 offset := by rw [parsed.1];exact destination
    have different : name≠token := by intro equal;simp only [SectorLisp.X86.firstInitialName,equal,ite_true] at sourceResult;cases sourceResult
    have mismatch : token≠name := fun same => different same.symm
    obtain ⟨consumed,next,firstEvents,_,_,_,firstRun,firstBios,nextIp,nextSi,nextDi,_,nextRegs,nextMemory,nextSegments,
      nextResources,nextScan,nextToken,nextWords,nextReady,nextQueue,nextCursor,nextKeyboard⟩ :=
      fullCompile_intern_count_entry_rejected_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep
        queue cursor scan member source offsetDi count lengthBound mismatch platform ready
    have tailScan : SectorLisp.X86.SymbolScanRep next.bus.machine.arch (start+name.length+1) rest finish := by
      refine ⟨parsed.2,?_,nextScan.terminal,nextScan.bounded⟩
      intro address spelling tailMember;exact nextScan.names address spelling (List.mem_cons_of_mem _ tailMember)
    have nextDestination : next.bus.machine.arch.regs .di=BitVec.ofNat 16 (start+name.length+1) := by simpa only [parsed.1] using nextDi
    have nextCount : next.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) :=
      (nextRegs .bp (by decide) (by decide) (by decide) (by decide)).trans count
    have later : SectorLisp.X86.firstInitialName token rest=none := by
      simpa only [SectorLisp.X86.firstInitialName,ite_eq_right different] using sourceResult
    obtain ⟨append,steps,final,lastEvents,appendFound,lastRun,lastBios,ip,si,di,cx,ax,bp,dx,sp,memory,segments,
      resources,_,finalToken,words,quiet,finalKeyboard⟩ :=
      ih nextResources nextKeyboard nextIp nextToken nextQueue nextCursor tailScan nextSi nextDestination nextCount later nextReady.at_final
    have finalMemory := memory.trans nextMemory
    have finalSegments := segments.trans nextSegments
    have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
    simp only [List.nil_append] at bios
    exact ⟨append,(5+(3+(2+(3*(name.length-(consumed-1)+1)+1)))+2)+steps,final,firstEvents++lastEvents,
      appendFound,RunControl.steps_trans firstRun lastRun,bios,ip,si,di,cx,ax,
      bp.trans (nextRegs .bp (by decide) (by decide) (by decide) (by decide)),
      dx.trans (nextRegs .dx (by decide) (by decide) (by decide) (by decide)),
      sp.trans (nextRegs .sp (by decide) (by decide) (by decide) (by decide)),finalMemory,finalSegments,resources,
      SectorLisp.X86.symbol_scan_frame scan (by intro address inside;rw [finalMemory,finalSegments]),finalToken,
      fun address => (words address).trans (nextWords address),
      (nextReady.trans quiet.toNativeReady).fresh quiet.queue quiet.cursor,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_ordered_missing_source_events
