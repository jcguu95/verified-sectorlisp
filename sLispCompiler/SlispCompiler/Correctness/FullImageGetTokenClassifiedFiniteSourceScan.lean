/- Ordinary finite scanner induction over actual remaining keys, with the
   exact original key ledger. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenRepeatSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenClassifiedFinishSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenFiniteSourceScan
import SlispCompiler.Correctness.FullImageGetTokenReadyScan
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem FullImageTokenKeyboardDomain.scan_classified_source_events
    (queued auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {world : SectorLisp.X86.BiosWorld} {cursor : Word} {token : List Byte}
    {keys : List SectorLisp.X86.BiosKey} {result : SectorLisp.X86.TokenScanResult}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch
      limit reserve target scratch world cursor token keys.length)
    (input : world.keys=keys)
    (observed : scanTokenReady (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) token keys=some result)
    (shape : FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) token)
    (savedCharacter : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat →
      (BitVec.ofNat 8 (before.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (prefetchCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests keys result.consumed}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch result.token ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧
      final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+result.token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41]) := by
  dsimp only
  induction keys generalizing queued semantic before world cursor token result with
  | nil => simp only [scanTokenReady] at observed;cases observed
  | cons key rest ih =>
    have available : world.keys=key::rest := input
    have current : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch
        limit reserve target scratch world cursor token (rest.length+1) := by
      simpa only [List.length_cons] using domain
    by_cases keep : SectorLisp.X86.tokenDecisionTarget (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
        (SectorLisp.X86.normalizeEchoByte key.ascii)=88
    · cases tail : scanTokenReady (SectorLisp.X86.normalizeEchoByte key.ascii)
        (SectorLisp.X86.appendTokenByte (SectorLisp.X86.normalizeEchoByte key.ascii) token) rest with
      | none => simp only [scanTokenReady,keep,ite_true,tail,Option.map_none] at observed;cases observed
      | some nextResult =>
        have same : {nextResult with consumed:=nextResult.consumed+1}=result := by
          simpa only [scanTokenReady,keep,ite_true,tail,Option.map_some,Option.some.injEq] using observed
        cases same
        obtain ⟨middle,firstEvents,firstCount,followingQueued,firstRun,_,firstBios,middleDomain,middleSp,_,middleDl,middleSaved,
          middleBuffer,middleBoundary,middleWords,middleWord,middleQueue,middleCursor,middleOdd,middleReady⟩ :=
          current.repeat_source_events queued auxiliary profiles haltProfile waitProfile compiled available keep queue prefetchCursor oddQueued platform ready
        have middleObserved : scanTokenReady (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl)
            (SectorLisp.X86.appendTokenByte (SectorLisp.X86.normalizeEchoByte key.ascii) token) rest=some nextResult := by
          rw [middleDl];exact tail
        have middleShape : FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl)
            (SectorLisp.X86.appendTokenByte (SectorLisp.X86.normalizeEchoByte key.ascii) token) := by
          rw [middleDl];exact shape.repeat keep
        have middleSavedCharacter : 32<(SectorLisp.X86.readByteReg middle.bus.machine.arch .dl).toNat →
            (BitVec.ofNat 8 (middle.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg middle.bus.machine.arch .dl := by
          rw [middleDl];exact middleSaved
        obtain ⟨final,secondEvents,secondCount,finalCursor,secondRun,_,secondBios,resources,keyboard,tokenOut,ip,sp,dl,bp,
          buffer,boundary,words,quiet,diExact,opening,closing⟩ :=
          ih (queued:=followingQueued) middleDomain rfl middleObserved middleShape middleSavedCharacter middleQueue middleCursor middleOdd {middleReady with inputs:=rfl}
        have bios := SectorLisp.X86.bios_execution_append firstBios secondBios
        refine ⟨final,firstEvents++secondEvents,firstCount+secondCount,finalCursor,
          RunControl.steps_trans firstRun secondRun,?_,?_,?_,?_,tokenOut,ip.trans middleWord,?_,dl,bp,
          buffer.trans middleBuffer,boundary.trans middleBoundary,?_,{quiet with inputs:=quiet.inputs.trans middleReady.inputs},diExact,opening,closing⟩
        · exact SectorLisp.X86.bios_execution_steps (by
            simpa only [fullImageSourceScanRequests,fullImageSourceScanEvents,List.take_succ_cons,List.flatMap_cons,List.append_assoc] using bios)
        · simpa only [fullImageSourceScanRequests,fullImageSourceScanEvents,List.take_succ_cons,List.flatMap_cons,List.append_assoc] using bios
        · simpa only [fullImageSourceScanRequests,List.take_succ_cons,List.flatMap_cons,List.append_assoc] using resources
        · simpa only [fullImageSourceScanRequests,List.take_succ_cons,List.flatMap_cons,List.append_assoc] using keyboard
        · rw [sp,middleSp]
        · intro offset above bounded
          exact (words offset (by rw [middleSp];exact above) bounded).trans (middleWords offset above bounded)
    · rw [scanTokenReady,ite_eq_right keep] at observed
      have same : (⟨token,SectorLisp.X86.normalizeEchoByte key.ascii,key,rest,1⟩ : SectorLisp.X86.TokenScanResult)=result := Option.some.inj observed
      cases same
      obtain ⟨final,events,count,run,core,bios,ip,sp,_,_,_,bp,dl,resources,tokenOut,buffer,boundary,words,quiet,keyboard,diExact,opening,closing⟩ :=
        current.classified_finish_source_events queued auxiliary profiles haltProfile waitProfile compiled available keep shape savedCharacter queue prefetchCursor oddQueued platform ready
      refine ⟨final,events,count,cursor+2,run,core,?_,?_,?_,tokenOut,ip,sp,dl,bp,buffer,boundary,words,quiet,diExact,opening,closing⟩
      · simpa only [fullImageSourceScanRequests,fullImageSourceScanEvents,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil] using bios
      · simpa only [fullImageSourceScanRequests,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil] using resources
      · simpa only [fullImageSourceScanRequests,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil] using keyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.scan_classified_source_events
