import SlispCompiler.Correctness.FullImageInternCountEntryRejectedSourceEvents
import SlispCompiler.Correctness.FullImageInternCountEntryMatchedSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- Ordered first-name search constructs one actual event trace, including
   arbitrary rejected prefixes and duplicate spellings. POP CX/RET are separate.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_ordered_match_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve start finish symbol : Nat}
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
    (sourceResult : SectorLisp.X86.firstInitialName token records=some symbol)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (matched steps : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 33=.ok matched ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 matched ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 symbol ∧ final.bus.machine.arch.regs .cx=0 ∧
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
  | nil => simp [SectorLisp.X86.firstInitialName] at sourceResult
  | cons head rest ih =>
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ SectorLisp.X86.initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [SectorLisp.X86.initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have member : (offset,name)∈(offset,name)::rest := by simp
    have offsetDi : before.bus.machine.arch.regs .di=BitVec.ofNat 16 offset := by rw [parsed.1];exact destination
    by_cases equal : name=token
    · subst name
      have chosen : offset=symbol := by
        simpa only [SectorLisp.X86.firstInitialName,ite_true,Option.some.injEq] using sourceResult
      obtain ⟨matched,final,events,matchedFound,run,bios,ip,ax,cx,regs,memory,segments,resources,finalScan,finalToken,words,quiet,finalKeyboard⟩ :=
        fullCompile_intern_count_entry_matched_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep
          queue cursor scan member source offsetDi count lengthBound platform ready
      exact ⟨matched,8,final,events,matchedFound,run,bios,ip,by simpa only [chosen] using ax,cx,
        regs .bp (by decide) (by decide) (by decide) (by decide),regs .dx (by decide) (by decide) (by decide) (by decide),
        regs .sp (by decide) (by decide) (by decide) (by decide),memory,segments,resources,finalScan,finalToken,words,quiet,finalKeyboard⟩
    · have mismatch : token≠name := fun same => equal same.symm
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
      have later : SectorLisp.X86.firstInitialName token rest=some symbol := by
        simpa only [SectorLisp.X86.firstInitialName,ite_eq_right equal] using sourceResult
      obtain ⟨matched,steps,final,lastEvents,matchedFound,lastRun,lastBios,ip,ax,cx,bp,dx,sp,memory,segments,
        resources,_,finalToken,words,quiet,finalKeyboard⟩ :=
        ih nextResources nextKeyboard nextIp nextToken nextQueue nextCursor tailScan nextSi nextDestination nextCount later nextReady.at_final
      have finalMemory := memory.trans nextMemory
      have finalSegments := segments.trans nextSegments
      have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
      simp only [List.nil_append] at bios
      exact ⟨matched,(5+(3+(2+(3*(name.length-(consumed-1)+1)+1)))+2)+steps,final,firstEvents++lastEvents,
        matchedFound,RunControl.steps_trans firstRun lastRun,bios,ip,ax,cx,
        bp.trans (nextRegs .bp (by decide) (by decide) (by decide) (by decide)),
        dx.trans (nextRegs .dx (by decide) (by decide) (by decide) (by decide)),
        sp.trans (nextRegs .sp (by decide) (by decide) (by decide) (by decide)),finalMemory,finalSegments,resources,
        SectorLisp.X86.symbol_scan_frame scan (by intro address inside;rw [finalMemory,finalSegments]),finalToken,
        fun address => (words address).trans (nextWords address),
        (nextReady.trans quiet.toNativeReady).fresh quiet.queue quiet.cursor,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_ordered_match_source_events
