import SectorLisp.AssemblyConcreteNames
import SectorLisp.X86.EvalApplicationRuntimeSpareCallsBios
import SectorLisp.X86.EvalRuntimeGcSpareBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The complete actual application continuation from429 through both calls
and car-first GC. Initial typed atomic fields and the full common spare limit
derive all intermediate field/byte floors; concrete semantic name monotonicity
and atomic preservation derive GC's current field conditions. Only genuine
recursive machine IHs and the explicit heap/value/resource conditions remain. -/
theorem eval_runtime_application_continuation_spare_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle current : RuntimeEvalState}
    {before : State} {limit : Nat} {function arguments values environment result root : Ptr}
    {firstEvents secondEvents : List BiosEvent} {heap : Heap} {next : Nat} {v : Value}
    (rep : RuntimeSpareRep input before limit)
    (functionWord : before.regs .ax=encodePtr function) (argumentWord : before.regs .di=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr environment)
    (functionBound : PtrInHeap input.eval.data.next function) (argumentBound : PtrInHeap input.eval.data.next arguments)
    (environmentBound : PtrInHeap input.eval.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=429)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (upper : (before.regs .sp).toNat+1<32768)
    (valid : HeapInvariant current.eval.data.heap current.eval.data.next) (value : Represents current.eval.data.heap result v)
    (gcStack : 516+4*(v.depth+1)≤(before.regs .sp).toNat) (capacity : current.eval.data.next+v.cells<8192)
    (initialFields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<input.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr)
    (gcSpareFloor : limit+1+4+4*(v.depth+1)≤(before.regs .sp).toNat)
    (evlisEval : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyEval : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result heap next root)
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
    ∃ evlisSteps applySteps out, BiosExecution ((4+(evlisSteps+(3+applySteps)))+(23+23*(next-input.eval.data.next))) before out
        input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval (runtimeCollect current heap next).eval before out root ∧
      RuntimeSpareRep (runtimeCollect current heap next) out limit := by
  have ordered := rep.spare.ordered
  have lower : 520≤(before.regs .sp).toNat := by omega
  have floor : limit<(before.regs .sp).toNat-8 := by omega
  have inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8 := by
    intro symbol car cdr defined
    have bound := (initialFields symbol car cdr defined).1
    omega
  obtain ⟨evlisSteps,applySteps,gcEntry,callBios,gcPre,gcRep⟩ := eval_runtime_application_calls_bios_to_gc rep
    functionWord argumentWord environmentWord functionBound argumentBound environmentBound loaded entry cs ss lower upper
    inputAtomicBelow floor evlisEval applyEval evlisMachine applyMachine
  have first : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat (before.regs .sp) 2 (by omega)
  have second : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [first]; omega)
  have actualStack : (gcEntry.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [gcPre.stack,second,first]
    omega
  have currentAtomic : current.eval.atomicFields=input.eval.atomicFields :=
    (AssemblyConcrete.apply_atomic_fields applyEval).trans (AssemblyConcrete.evlis_atomic_fields evlisEval)
  have names := runtime_name_frame_trans (AssemblyConcrete.evlis_name_frame evlisEval) (AssemblyConcrete.apply_name_frame applyEval)
  have nameOrder := names.1
  have fields : ∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr := by
    intro symbol car cdr defined
    rw [currentAtomic] at defined
    have original := initialFields symbol car cdr defined
    exact ⟨by have bound := original.1; omega,original.2.1,original.2.2⟩
  obtain ⟨out,gcBios,post,outputRep⟩ := eval_runtime_application_gc_car_first_spare_bios profile gcPre gcRep valid value
    cs ss es bx forward lower (by rw [actualStack]; omega) (by rw [actualStack]; omega) capacity fields
    (by rw [actualStack]; omega)
  have combined := bios_execution_append callBios gcBios
  exact ⟨evlisSteps,applySteps,out,by simpa only [List.append_nil] using combined,post,outputRep⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_continuation_spare_bios
