import SlispCompiler.Correctness.FullImageEvconSelectedPushBiosEvents
import SlispCompiler.Correctness.FullImageEvCadr3SourceBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Selected 402 actually pushes the source clause, then POP/CDR/CAR derives
its body. Four SAME event/Core/BIOS steps restore the parent reserve and SP. -/
theorem fullCompile_evcon_selected_body_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (tailCell : AssemblyLisp.fetch semantic.eval clause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,bodyRest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xe9 409 410 := by
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushIP,pushSP,pushRegs,saved,pushCommon,pushData,pushWords,pushQuiet⟩ :=
    fullCompile_evcon_selected_push_bios_events biosWorld profiles haltProfile waitProfile compiled pre data entry covered dataLower clausesCell clausesWord platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have pushedNat : (pushed.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [pushSP];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (pushed.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [pushedNat];have := pre.room.upper;omega
  have freshPush : FullImageGcRecursiveEventQuiet pushed pushed := {pushQuiet with inputs:=rfl}
  obtain ⟨final,suffixEvents,suffixRun,suffixCore,suffixBios,common,ip,ax,bound,di,sp,si,memory,words,loaded,resumed⟩ :=
    fullCompile_evcadr3_source_bios_events biosWorld profiles haltProfile waitProfile compiled pushCommon pushIP upper saved tailCell bodyCell pushData platform freshPush
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [sp,pushSP,BitVec.sub_add_cancel]
  have parentRoom : SectorLisp.X86.RuntimeStackRoom semantic final.bus.machine.arch limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [finalSP];exact pre.room.lower
    · rw [finalSP];exact pre.room.upper
    · rw [finalSP];exact pre.room.spare
    · intro symbol car cdr found;rw [finalSP];exact pre.room.atomic symbol car cdr found
  have restored : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := {common with room:=parentRoom}
  have appended := SectorLisp.X86.bios_execution_append pushBios suffixBios
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  exact ⟨final,_,.next pushRun suffixRun,.succ pushCore suffixCore,bios,ip,ax,bound,di,finalSP,
    si.trans (pushRegs .si (by decide)),restored,loaded,
    fun offset above bounded => (words offset).trans (pushWords offset above bounded),
    {resumed with inputs:=resumed.inputs.trans pushQuiet.inputs}⟩

end SlispCompiler.Correctness
