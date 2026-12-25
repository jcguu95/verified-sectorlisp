import SlispCompiler.Correctness.FullImageEvalApplyAnonymous12Events
import SlispCompiler.Correctness.FullImagePairlisPrep4Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyAnonymous16Returned (auxiliary parameterAuxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisPrep4Returned profiles (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before)

structure FullImageApplyFirstConsPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : ArchitecturalState) (limit reserve mark : Nat) (p ps q qs localEnvironment functionTail : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve localEnvironment
  entry : out.ip = 240
  argumentCar : out.regs .ax = SectorLisp.X86.encodePtr q
  parameterCar : out.regs .di = SectorLisp.X86.encodePtr p
  argumentTail : out.regs .si = SectorLisp.X86.encodePtr qs
  parameterTail : SectorLisp.X86.loadWord out .ss (out.regs .sp+2) = SectorLisp.X86.encodePtr ps
  returnWord : SectorLisp.X86.loadWord out .ss (out.regs .sp) = 358
  functionTail : SectorLisp.X86.loadWord out .ss (out.regs .sp+4) = SectorLisp.X86.encodePtr functionTail
  evalReturn : SectorLisp.X86.loadWord out .ss (out.regs .sp+6) = 440
  savedMark : SectorLisp.X86.loadWord out .ss (out.regs .sp+8) = SectorLisp.X86.encodeCell mark
  savedEnvironment : SectorLisp.X86.loadWord out .ss (out.regs .sp+10) = SectorLisp.X86.encodePtr localEnvironment
  stack : out.regs .sp = before.regs .sp-2-2-2
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord out .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- All sixteen actual instructions435→240 share one source/caller/event
endpoint. Source cells and resource bounds derive the CALL arguments. -/
theorem fullCompile_eval_apply_anonymous16_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve childReserve mark address : Nat}
    {values localEnvironment tag functionTail parameters bodyTail p ps q qs : Ptr}
    (auxiliary parameterAuxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr (.cell address))
    (valuesWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.cell address))
    (valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (covered : 6+childReserve ≤ reserve)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail = some (parameters,bodyTail))
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap values = some (q,qs))
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 16 before.bus.machine.arch
        (fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch ∧
      FullImageApplyFirstConsPost image semantic before.bus.machine.arch
        (fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch
        limit childReserve mark p ps q qs localEnvironment functionTail ∧
      FullImageGcRecursiveEventQuiet before
        (fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstPost,firstQuiet⟩ :=
    fullCompile_eval_apply_anonymous12_events auxiliary parameterAuxiliary profiles haltProfile waitProfile compiled pre entry
      savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment upper (by omega : 2+(4+childReserve) ≤ reserve)
      functionCell tailCell parameterCell argumentCell platform quiet
  let middle := fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before
  let final := fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before
  obtain ⟨lastEvents,lastRun,lastCore,lastArch,lastPost,lastQuiet⟩ :=
    fullCompile_pairlis_prep4_events (before := middle) profiles haltProfile waitProfile compiled firstPost.common
      (by omega : 4+childReserve ≤ 4+childReserve) parameterCell argumentCell firstPost.parametersWord firstPost.argumentTailField
      firstPost.carWord platform {firstQuiet with inputs := rfl}
  have decrement : (middle.bus.machine.arch.regs .sp).toNat = (before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [firstPost.stack]
    exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have upperMiddle : (middle.bus.machine.arch.regs .sp).toNat+7 < 32768 := by rw [decrement];omega
  have sp : final.bus.machine.arch.regs .sp = middle.bus.machine.arch.regs .sp-2-2 := lastPost.stack
  have slots (extra : Word) : final.bus.machine.arch.regs .sp+(4+extra) = middle.bus.machine.arch.regs .sp+extra := by
    rw [sp,BitVec.sub_sub]
    change middle.bus.machine.arch.regs .sp-4+(4+extra) = _
    rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
  have smallNat (extra : Nat) (bound : extra ≤ 6) :
      (middle.bus.machine.arch.regs .sp+BitVec.ofNat 16 extra).toNat = (middle.bus.machine.arch.regs .sp).toNat+extra := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (_+extra%65536)%65536 = _
    rw [Nat.mod_eq_of_lt (by omega : extra < 65536),Nat.mod_eq_of_lt (by omega)]
  have words (extra : Nat) (bound : extra ≤ 6) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+BitVec.ofNat 16 (4+extra)) =
      SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp+BitVec.ofNat 16 extra) := by
    rw [show (BitVec.ofNat 16 (4+extra) : Word) = 4+BitVec.ofNat 16 extra from (BitVec.ofNat_add_ofNat 4 extra).symm,slots]
    exact lastPost.callerWords _ (by rw [smallNat extra bound];omega) (by rw [smallNat extra bound];omega)
  have tail : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr functionTail := by
    have first : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp+(0 : Word)) = SectorLisp.X86.encodePtr functionTail := by
      simpa [SectorLisp.X86.loadWord] using firstPost.savedTail
    exact (words 0 (by decide)).trans first
  have evalReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+6) = 440 :=
    (words 2 (by decide)).trans firstPost.returnWord
  have markWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+8) = SectorLisp.X86.encodeCell mark :=
    (words 4 (by decide)).trans firstPost.savedMark
  have environmentWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+10) = SectorLisp.X86.encodePtr localEnvironment :=
    (words 6 (by decide)).trans firstPost.savedEnvironment
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (lastPost.callerWords offset (by rw [decrement];omega) bounded).trans (firstPost.callerWords offset above bounded)
  have stack : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2-2-2 := lastPost.stack.trans (congrArg (fun word : Word => word-2-2) firstPost.stack)
  have post : FullImageApplyFirstConsPost image semantic before.bus.machine.arch final.bus.machine.arch
      limit childReserve mark p ps q qs localEnvironment functionTail :=
    ⟨lastPost.common,lastPost.entry,lastPost.argumentCar,lastPost.parameterCar,lastPost.argumentTail,lastPost.parameterTail,
      lastPost.returnWord,tail,evalReturn,markWord,environmentWord,stack,callers⟩
  exact ⟨_,RunControl.steps_trans firstRun lastRun,fullImageGcArchitectureCore_steps_trans firstCore lastCore,post,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
