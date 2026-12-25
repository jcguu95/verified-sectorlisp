import SlispCompiler.Correctness.FullImageNativeSourceLiveMovePopBiosEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- All actual compiler header routes share one legal event/Core/CPU/BIOS run:
first reject6, second reject10, success12 restoring SI and the charged reserve.
The body queue is either fresh or the RAM-derived next opcode. -/
theorem fullCompile_native_source_header_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (nativeSourceHeaderCount head tail site before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (nativeSourceHeaderCount head tail site before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (nativeSourceHeaderCount head tail site before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeaderFinal head tail node site reject before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero &&
        nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then site+37 else reject) ∧
      final.bus.machine.arch.regs .si=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero &&
        nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then before.bus.machine.arch.regs .si else before.bus.machine.arch.regs .ax) ∧
      final.bus.machine.arch.regs .sp=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero &&
        nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then before.bus.machine.arch.regs .sp else before.bus.machine.arch.regs .sp-2) ∧
      ((nativeSourceHeader4 head before.bus.machine.arch).flags.zero && nativeSourceHeaderSecondZero head tail site before.bus.machine.arch=true →
        final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*node)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit
        (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero && nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then childReserve+2 else childReserve) localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero && nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then
        if site%2=1 then [] else [final.bus.machine.arch.memory (SectorLisp.X86.physical (final.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+37)))] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero && nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then
        BitVec.ofNat 16 (site+37+(if site%2=1 then 0 else 1)) else final.bus.machine.arch.ip) := by
  obtain ⟨head,tail,reject,fields,fieldsEvents,cell,rejectFound,fieldsRun,fieldsCPU,fieldsCore,fieldsBios,fieldsArch,fieldsIP,fieldsSI,fieldsSP,
      saved,fieldsCommon,fieldsWords,fieldsQuiet⟩ :=
    fullCompile_native_source_fields_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  cases first : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
  · exact ⟨head,tail,reject,fields,fieldsEvents,cell,rejectFound,fieldsRun,
      by simpa [nativeSourceHeaderCount,first] using fieldsCPU,
      by simpa [nativeSourceHeaderCount,first] using fieldsCore,
      by simpa [nativeSourceHeaderCount,first] using fieldsBios,
      by simpa [nativeSourceHeaderFinal,first] using fieldsArch,
      by simpa [first] using fieldsIP,by simpa [first] using fieldsSI,by simpa [first] using fieldsSP,
      by simp [first],by simpa [first] using fieldsCommon,fieldsWords,fieldsQuiet.toNativeReady,
      by simpa [first] using fieldsQuiet.queue,by simpa [first] using fieldsQuiet.cursor⟩
  · simp only [first,ite_true] at fieldsCPU fieldsCore fieldsBios fieldsArch
    cases second : nativeSourceHeaderSecondZero head tail site before.bus.machine.arch
    · exact ⟨head,tail,reject,fields,fieldsEvents,cell,rejectFound,fieldsRun,
        by simpa [nativeSourceHeaderCount,first,second] using fieldsCPU,
        by simpa [nativeSourceHeaderCount,first,second] using fieldsCore,
        by simpa [nativeSourceHeaderCount,first,second] using fieldsBios,
        by simpa [nativeSourceHeaderFinal,first,second] using fieldsArch,
        by simpa [first,second] using fieldsIP,by simpa [first,second] using fieldsSI,by simpa [first,second] using fieldsSP,
        by simp [first,second],by simpa [first,second] using fieldsCommon,fieldsWords,fieldsQuiet.toNativeReady,
        by simpa [first,second] using fieldsQuiet.queue,by simpa [first,second] using fieldsQuiet.cursor⟩
    · have bodyEntry : fields.bus.machine.arch.ip=BitVec.ofNat 16 (site+33) := by simpa [first,second] using fieldsIP
      have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
        SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
      have upper : (fields.bus.machine.arch.regs .sp).toNat+3<32768 := by
        rw [fieldsSP,number];have := pre.room.upper;omega
      obtain ⟨final,tailEvents,tailRun,tailCPU,tailCore,tailBios,tailArch,ip,ax,si,sp,common,words,quiet,bytes,cursor⟩ :=
        fullCompile_native_source_move_pop_live_bios_events world profiles haltProfile waitProfile compiled nodeBound fieldsCommon upper
          found bodyEntry fieldsQuiet.queue fieldsQuiet.cursor platform {fieldsQuiet.toNativeReady with inputs:=rfl}
      have cpu : SectorLisp.X86.RuntimeCore.Steps 12 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans fieldsCPU tailCPU
      have core : SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch final.bus.machine.arch := fullImageGcArchitectureCore_steps_trans fieldsCore tailCore
      have arch : final.bus.machine.arch=nativeSourceHeaderFinal head tail node site reject before.bus.machine.arch := by
        simpa [nativeSourceHeaderFinal,first,second] using tailArch.trans (congrArg (nativeSourceMovePop node) fieldsArch)
      have restoredSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := si.trans saved
      have restoredSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [sp,fieldsSP];exact BitVec.sub_add_cancel _ _
      have memory : final.bus.machine.arch.memory=fields.bus.machine.arch.memory := by rw [tailArch];rfl
      have segments : final.bus.machine.arch.segments=fields.bus.machine.arch.segments := by rw [tailArch];rfl
      rw [←memory,←segments] at bytes
      exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans fieldsRun tailRun,
        by simpa [nativeSourceHeaderCount,first,second] using cpu,
        by simpa [nativeSourceHeaderCount,first,second] using core,
        by simpa [nativeSourceHeaderCount,first,second] using SectorLisp.X86.bios_execution_base_steps cpu world,
        arch,by simpa [first,second] using ip,by simpa [first,second] using restoredSI,by simpa [first,second] using restoredSP,
        by intro _;exact ax,by simpa [first,second] using common,
        fun offset above bounded => (words offset).trans (fieldsWords offset above bounded),fieldsQuiet.toNativeReady.trans quiet,
        by simpa [first,second] using bytes,by simpa [first,second] using cursor⟩

/-- Current semantic CAR and CDR determine all header routes and the actual
body/reject endpoint. No static field equality or initial snapshot is required. -/
theorem fullCompile_native_source_header_current_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeaderFinal head tail node site reject before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
        ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then site+37 else reject) ∧
      final.bus.machine.arch.regs .si=(if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
        ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then before.bus.machine.arch.regs .si else before.bus.machine.arch.regs .ax) ∧
      final.bus.machine.arch.regs .sp=(if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
        ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then before.bus.machine.arch.regs .sp else before.bus.machine.arch.regs .sp-2) ∧
      (((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) && ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0)=true →
        final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*node)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit
        (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) && ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then childReserve+2 else childReserve) localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) && ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then
        if site%2=1 then [] else [final.bus.machine.arch.memory (SectorLisp.X86.physical (final.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+37)))] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) && ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then
        BitVec.ofNat 16 (site+37+(if site%2=1 then 0 else 1)) else final.bus.machine.arch.ip) := by
  obtain ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,ax,common,words,quiet,bytes,cursor⟩ :=
    fullCompile_native_source_header_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  have car := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  have cdr := fullCompile_native_source_current_cdr_guard (head:=head) (tail:=tail) (site:=site) compiled pre covered cell word
  simp only [nativeSourceHeaderCount,car.2,cdr] at cpu core bios
  rw [car.2,cdr] at ip si sp ax common bytes cursor
  exact ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,ax,common,words,quiet,bytes,cursor⟩

end SlispCompiler.Correctness
