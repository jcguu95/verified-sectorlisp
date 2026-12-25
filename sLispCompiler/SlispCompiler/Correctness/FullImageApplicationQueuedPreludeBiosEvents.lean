/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplicationPreludeBiosEvents
import SlispCompiler.Correctness.FullImageApplicationQueuedPush3BiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual application prelude saves environment, mark and function, then
CALL432 writes the true435 return. Full source Evlis entry and all common
resources belong to the SAME event/Core/BIOS endpoint. No callee history. -/
theorem fullCompile_application_queued_prelude4_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {headerStart : SectorLisp.X86.State}
    {limit reserve childReserve : Nat} {function arguments localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (application : FullImageEvalApplicationEntryPost image semantic.eval headerStart before.bus.machine.arch function arguments)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (nativeReserve : 15912≤reserve) (covered : 8+childReserve≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x52 429 430) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evalApplicationPrep4 before.bus.machine.arch ∧
      FullImageEvalApplicationEvlisPre image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments localEnvironment ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have parentLower := pre.room.lower
  obtain ⟨headEvents,headRun,headCore,headBios,headSame,headIP,headCommon,headData,headWords,headQuiet⟩ :=
    fullCompile_application_queued_push3_bios_events biosWorld profiles haltProfile waitProfile compiled pre data application.entry nativeReserve platform quiet
  let middle := fullImageApplicationQueuedPush3Returned profiles before
  let final := fullImageApplicationEvlisCallReturned profiles middle
  have middleLower : 512+(reserve-6)≤(middle.bus.machine.arch.regs .sp).toNat := headCommon.room.lower
  obtain ⟨tailEvent,tailRun,tailCore,common,loaded,ip,returnWord,tailQuiet⟩ :=
    fullCompile_application_evlis_call_events (before := middle) (childReserve := childReserve) profiles haltProfile waitProfile compiled headCommon
      (by omega) headIP headData (by omega) platform {headQuiet with inputs:=rfl}
  have cpu := fullCompile_application_evlis_call_cpu compiled headCommon.runtimeWrites headCommon.codeSegment headIP
  have tailBios : SectorLisp.X86.BiosExecution 1 middle.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu tailCore) (.zero _ biosWorld)
  have core : SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _))
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  have same : final.bus.machine.arch=SectorLisp.X86.evalApplicationPrep4 before.bus.machine.arch := by
    change fullImageApplicationEvlisCallArch middle.bus.machine.arch=_
    rw [headSame];rfl
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have sourceEntry := (fullCompile_evalApplicationPrelude_execution compiled pre.runtimeWrites application pre.codeSegment ss
    pre.environmentWord pre.environmentBound (by have := pre.room.lower;omega) pre.room.upper
    (by intro symbol car cdr found;have := pre.room.atomic symbol car cdr found;omega)).2
  have source : FullImageEvalApplicationEvlisPre image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments localEnvironment := by
    rw [same];exact sourceEntry
  have spNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    have stack : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 := by
      change before.bus.machine.arch.regs .sp-2-2-2=before.bus.machine.arch.regs .sp-6
      simp [BitVec.sub_sub]
    rw [stack];exact SectorLisp.X86.word_decrement_toNat _ 6 (by have := pre.room.lower;omega)
  have middleSS : middle.bus.machine.arch.segments .ss=0x7c0 := by rw [headCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (fullImage_application_evlis_call_caller_word (st := middle.bus.machine.arch) middleSS
      (by omega) headCommon.room.upper (by rw [spNat];omega) bounded).trans (headWords offset above bounded)
  exact ⟨final,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),core,bios,same,source,common,loaded,callers,
    {tailQuiet with inputs:=tailQuiet.inputs.trans headQuiet.inputs}⟩

/-- Actual fallthrough's retained opcode is incompatible with the old fresh
entry contract. This is an interface mismatch, not a program counterexample. -/
theorem fullImage_application_queued_not_fresh
    {before final : InputControl.State Memory}
    (queued : FullImagePairlisQueuedQuiet before final 0x52 429 430) :
    ¬ FullImageGcRecursiveEventQuiet before final := by
  intro fresh
  have same := queued.queue.symm.trans fresh.queue
  cases same

end SlispCompiler.Correctness
