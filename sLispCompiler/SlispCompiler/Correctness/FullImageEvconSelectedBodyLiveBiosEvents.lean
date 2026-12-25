import SlispCompiler.Correctness.FullImageEvconSelectedBodyBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageRel14BranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconRestoreLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconTestLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSelectedPushLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvCadr3SourceLiveEvents
import SlispCompiler.Correctness.FullImageEvCadr3SourceLiveBiosEvents

/- Current heap interfaces for actual Evcon execution. Original proofs and
loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_selected_body_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=402)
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
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xe9 409 410 := by
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushIP,pushSP,pushRegs,saved,pushCommon,pushWords,pushQuiet⟩ :=
    fullCompile_evcon_selected_push_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry covered dataLower clausesCell clausesWord platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have pushedNat : (pushed.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [pushSP];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (pushed.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [pushedNat];have := pre.room.upper;omega
  have freshPush : FullImageGcRecursiveEventQuiet pushed pushed := {pushQuiet with inputs:=rfl}
  obtain ⟨final,suffixEvents,suffixRun,suffixCore,suffixBios,common,ip,ax,bound,di,sp,si,memory,words,resumed⟩ :=
    fullCompile_evcadr3_source_live_bios_events biosWorld profiles haltProfile waitProfile compiled pushCommon pushIP upper saved tailCell bodyCell platform freshPush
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
    si.trans (pushRegs .si (by decide)),restored,
    fun offset above bounded => (words offset).trans (pushWords offset above bounded),
    {resumed with inputs:=resumed.inputs.trans pushQuiet.inputs}⟩

end SlispCompiler.Correctness
