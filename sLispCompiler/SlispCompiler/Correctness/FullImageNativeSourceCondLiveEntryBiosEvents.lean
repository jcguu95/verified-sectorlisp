import SlispCompiler.Correctness.FullImageNativeSourceCondBodyLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceLiveHeaderBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual native COND header and body construct one fourteen-instruction
run to Evcon with the current clause pointer and original caller resources.
Full Evcon evaluation/return is a subsequent obligation.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_source_cond_live_entry_bios_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat}
    {tail localEnvironment clauses : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 18,tail))
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 18,clauses))
    (clauseWord : SectorLisp.X86.encodePtr clauses=BitVec.ofNat 16 (pointerWord tail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ reject final events,
      lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (childReserve+2) localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,actualTail,reject,header,headerEvents,actualOriginal,rejectFound,headerRun,headerCPU,headerCore,headerBios,
      headerArch,headerIP,headerSI,headerSP,headerAX,headerCommon,headerWords,headerQuiet,headerBytes,headerCursor⟩ :=
    fullCompile_native_source_header_current_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered
      found entry queue next cell word platform ready
  have same := Option.some.inj (actualOriginal.symm.trans original)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst head;subst actualTail
  have carZero : ((SectorLisp.X86.encodePtr (.atom 18)-BitVec.ofNat 16 (pointerWord (.atom 18)))==0)=true := by
    simp [SectorLisp.X86.encodePtr,pointerWord]
  have cdrZero : ((SectorLisp.X86.encodePtr clauses-BitVec.ofNat 16 (pointerWord tail))==0)=true :=
    (nativeSource_word_sub_zero _ _).mpr clauseWord
  simp only [carZero,cdrZero,Bool.true_and,ite_true] at headerCPU headerCore headerBios headerIP headerSI headerSP headerCommon headerBytes headerCursor
  obtain ⟨actual,destination,actualFound,base,destinationFound,window⟩ := fullCompile_nativeSourceCondBody compiled node tail nodeBound original
  have sameSite : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image header.bus.machine.arch (site+37)
      (([0xbf]++wordBytes (pointerWord tail))++([0xe9]++relativeBytes destination (site+43))) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes,relativeBytes,List.append_assoc] using window) headerCommon.nativeCode
  have opcode : header.bus.machine.arch.memory (SectorLisp.X86.physical (header.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+37)))=0xbf := by
    rw [headerCommon.codeSegment];simpa only [Nat.add_zero] using literal 0 0xbf (by simp [wordBytes])
  let queued : Bool := decide (site%2=0)
  have bodyQueue : header.bus.machine.prefetch.bytes=if queued then [0xbf] else [] := by
    rw [headerBytes,opcode]
    by_cases even : site%2=0
    · have notOdd : ¬site%2=1 := by omega
      simp [queued,even,notOdd]
    · have odd : site%2=1 := by omega
      simp [queued,even,odd]
  have bodyCursor : header.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)) := by
    rw [headerCursor]
    by_cases even : site%2=0
    · have notOdd : ¬site%2=1 := by omega
      simp [queued,even,notOdd]
    · have odd : site%2=1 := by omega
      simp [queued,even,odd]
  have oddQueued : queued=true → (site+37)%2=1 := by
    intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  obtain ⟨final,bodyEvents,bodyRun,bodyCore,bodyCPU,bodyBios,bodyArch,bodyIP,bodyDI,bodySP,bodySI,common,bodyWords,bodyQuiet⟩ :=
    fullCompile_native_source_cond_body_live_bios_events world queued profiles haltProfile waitProfile compiled nodeBound original
      headerCommon found headerIP bodyQueue bodyCursor oddQueued platform {headerQuiet with inputs:=rfl}
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by
    rw [bodyArch]
    have headerResult := headerAX (by simp only [carZero,cdrZero,decide_true,Bool.true_and])
    change header.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*node)
    exact headerResult
  have cpu : SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans headerCPU bodyCPU
  have core : SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans headerCore bodyCore
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    {headerQuiet.trans bodyQuiet.toNativeReady with queue:=bodyQuiet.queue,cursor:=bodyQuiet.cursor}
  exact ⟨reject,final,_,rejectFound,RunControl.steps_trans headerRun bodyRun,core,cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,bodyIP,bodyDI.trans clauseWord.symm,ax,
    bodySP.trans headerSP,bodySI.trans headerSI,common,
    fun offset above bounded => (bodyWords offset).trans (headerWords offset above bounded),quiet⟩
end SlispCompiler.Correctness
