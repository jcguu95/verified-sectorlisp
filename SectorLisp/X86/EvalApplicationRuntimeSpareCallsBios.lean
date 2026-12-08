import SectorLisp.AssemblyConcreteAtomicFrame
import SectorLisp.X86.EvalApplicationRuntimeLowerFrames
import SectorLisp.X86.EvalApplicationCalls
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The real eight-byte setup, genuine child Evlis, reused Apply CALL and
genuine child Apply reach GC440 with complete runtime names/spare RAM and the
original mark/environment/caller frame. Middle atomic separation is derived
from full concrete Evlis semantics rather than assumed as an extra resource. -/
theorem eval_runtime_application_calls_bios_to_gc {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle current : RuntimeEvalState}
    {before : State} {limit : Nat} {function arguments values environment result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (functionWord : before.regs .ax=encodePtr function) (argumentWord : before.regs .di=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr environment)
    (functionBound : PtrInHeap input.eval.data.next function) (argumentBound : PtrInHeap input.eval.data.next arguments)
    (environmentBound : PtrInHeap input.eval.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=429)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (floor : limit<(before.regs .sp).toNat-8)
    (evlisEval : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyEval : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (evlisMachine : ∀ evlisEntry : State,
      EvalApplicationEvlisPre input.eval before evlisEntry function arguments environment → RuntimeSpareRep input evlisEntry limit →
      ∃ evlisSteps returned, BiosExecution evlisSteps evlisEntry returned input.eval.world middle.eval.world firstEvents ∧
        EvlisProcedurePost input.eval middle.eval evlisEntry returned values ∧ RuntimeSpareRep middle returned limit)
    (applyMachine : ∀ returned : State,
      EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment →
      EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next →
      RuntimeSpareRep middle (evalApplyPrep3 returned) limit →
      ∃ applySteps out, BiosExecution applySteps (evalApplyPrep3 returned) out middle.eval.world current.eval.world secondEvents ∧
        ApplyProcedurePost middle.eval current.eval (evalApplyPrep3 returned) out result ∧ RuntimeSpareRep current out limit) :
    ∃ evlisSteps applySteps out, BiosExecution (4+(evlisSteps+(3+applySteps))) before out
        input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      EvalApplicationGcPre input.eval current.eval before out result environment ∧ RuntimeSpareRep current out limit := by
  have setup := eval_application_evlis_entry rep.runtime.evaluation functionWord argumentWord environmentWord
    functionBound argumentBound environmentBound loaded entry cs ss lower upper inputAtomicBelow
  have prep := eval_application_prep_execution rep.runtime.evaluation.heap loaded entry cs ss lower upper
  have prepBios := bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift prep.1)) input.eval.world
  have frame := eval_application_prep_runtime_lower_frame entry rep.runtime.evaluation.heap.ds ss lower upper rep.spare.bounded floor
  have firstRep := runtime_lower_frame_rep (output := input) rep setup.2.1.representation rfl rfl frame
  obtain ⟨evlisSteps,returned,evlisBios,evlisCallee,returnedRep⟩ := evlisMachine (evalApplicationPrep4 before) setup.2.1 firstRep
  have firstPost := eval_application_evlis_return_bridge setup.2.1 evlisCallee environmentWord entry ss lower upper
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
  have thirdNat : (before.regs .sp-2-2-2).toNat=(before.regs .sp-2-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2-2) 2 (by rw [secondNat,firstNat]; omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [firstPost.stack,thirdNat,secondNat,firstNat]
    omega
  have returnedCs := (congrFun firstPost.segments .cs).trans cs
  have returnedSs := (congrFun firstPost.segments .ss).trans ss
  have returnedLower : 512≤(returned.regs .sp).toNat := by rw [returnedNat]; omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by rw [returnedNat]; omega
  have middleAtomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-6 := by
    intro symbol car cdr defined
    rw [AssemblyConcrete.evlis_atomic_fields evlisEval] at defined
    have below := inputAtomicBelow symbol car cdr defined
    omega
  have applySetup := eval_application_evlis_to_apply setup.2.1 evlisCallee environmentWord entry cs ss lower upper middleAtomicBelow
  have applyExact := eval_apply_prep_execution firstPost.representation.heap firstPost.code firstPost.entry
    returnedCs returnedSs returnedLower returnedUpper
  have applyPrepBios := bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift applyExact.1)) middle.eval.world
  have applyFloor : limit<(returned.regs .sp).toNat := by rw [returnedNat]; omega
  have applyFrame := eval_apply_prep_runtime_lower_frame firstPost.entry returnedRep.runtime.evaluation.heap.ds returnedSs
    returnedLower returnedUpper returnedRep.spare.bounded applyFloor
  have applyRep := runtime_lower_frame_rep (output := middle) returnedRep applySetup.2.1.representation rfl rfl applyFrame
  obtain ⟨applySteps,out,applyBios,applyCallee,outputRep⟩ := applyMachine returned firstPost applySetup.2.1 applyRep
  have combined := bios_execution_append prepBios (bios_execution_append evlisBios (bios_execution_append applyPrepBios applyBios))
  exact ⟨evlisSteps,applySteps,out,by simpa only [List.nil_append] using combined,
    eval_application_apply_return_bridge firstPost applySetup.2.1 applyCallee environmentWord environmentBound ss lower upper,outputRep⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_calls_bios_to_gc
