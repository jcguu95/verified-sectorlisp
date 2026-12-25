import SectorLisp.AssemblyConcreteEval
import SectorLisp.X86.EvlisRuntimeLowerFrames
import SectorLisp.X86.EvlisBiosCompose
import SectorLisp.X86.EvlisNilWorld

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Real POP239 and the six Cons instructions allocate the head/tail result
while preserving complete names and spare RAM. The output evaluator memory
and concrete heap-write layout come from the original actual Cons proof. -/
theorem evlis_cons_runtime_spare_bios {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    {headValue tailValues : Ptr} (rep : RuntimeSpareRep semantic before limit)
    (savedHead : loadWord before .ss (before.regs .sp)=encodePtr headValue)
    (tailWord : before.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.eval.data.next headValue) (tailBound : PtrInHeap semantic.eval.data.next tailValues)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=239)
    (room : semantic.eval.data.next+1<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768) :
    BiosExecution 7 before (evlisCons before) semantic.eval.world semantic.eval.world [] ∧
      EvlisConsPost semantic.eval before (evlisCons before) headValue tailValues ∧
      RuntimeSpareRep (runtimeAlloc semantic headValue tailValues) (evlisCons before) limit := by
  have run := evlis_cons_execution rep.runtime.evaluation savedHead tailWord headBound tailBound loaded entry room bx cs ss lower upper
  have post := run.2.2.1
  have popRep := runtime_spare_readonly_rep rep (evlis_cons_pop_rep rep.runtime.evaluation) rfl rfl
  have stackNat : ((evlisConsPop before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    change (before.regs .sp+2).toNat=(before.regs .sp).toNat+2
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have bounded := (before.regs .sp).isLt
    omega
  have layout := machineHeap_cons_layout popRep.runtime.evaluation.heap room cs ss bx
    (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have represented := runtime_cons_spare_rep popRep layout post.representation
  exact ⟨bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift run.1)) semantic.eval.world,
    post,represented⟩

/-- Both genuine recursive callees carry the concrete metadata/spare post.
The actual head prefix derives its child representation; after the head
returns, the real tail prefix derives the next one. No successful prefix RAM
post is assumed. Atomic separation of the semantic middle state is explicit. -/
theorem evlis_nonempty_runtime_spare_bios_continuation
    {input middle final : RuntimeEvalState} {before : State} {limit : Nat}
    {items head tail headValue tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (itemsWord : before.regs .di=encodePtr items)
    (bx : before.regs .bx=2) (loaded : RuntimeCodeLoaded before) (entry : before.ip=227)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (headAtomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (floor : limit<(before.regs .sp).toNat-4) (room : final.eval.data.next+1<8192)
    (headMachine : ∀ headEntry : State,
      EvlisHeadPre input.eval before headEntry items head tail → RuntimeSpareRep input headEntry limit →
      ∃ headSteps headReturned, BiosExecution headSteps headEntry headReturned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval headEntry headReturned headValue ∧ RuntimeSpareRep middle headReturned limit)
    (tailMachine : ∀ headReturned : State,
      EvlisHeadReturnPost input.eval middle.eval before headReturned tail headValue →
      EvlisTailPre middle.eval headReturned (evlisTailPrep3 headReturned) tail headValue →
      RuntimeSpareRep middle (evlisTailPrep3 headReturned) limit →
      ∃ tailSteps tailReturned, BiosExecution tailSteps (evlisTailPrep3 headReturned) tailReturned
          middle.eval.world final.eval.world secondEvents ∧
        EvlisProcedurePost middle.eval final.eval (evlisTailPrep3 headReturned) tailReturned tailValues ∧
        RuntimeSpareRep final tailReturned limit) :
    ∃ headSteps tailSteps out, BiosExecution (3+(headSteps+(3+(tailSteps+7)))) before out
        input.eval.world final.eval.world (firstEvents++secondEvents) ∧
      EvlisProcedurePost input.eval (runtimeAlloc final headValue tailValues).eval before out (.cell final.eval.data.next) ∧
      RuntimeSpareRep (runtimeAlloc final headValue tailValues) out limit := by
  have setup := evlis_head_entry rep.runtime.evaluation itemsCell itemsWord bx loaded entry cs ss lower upper inputAtomicBelow
  have prep := evlis_prep_execution rep.runtime.evaluation.heap loaded entry cs ss lower upper
  have prepBios := bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift prep.1)) input.eval.world
  have firstFrame := evlis_prep_runtime_lower_frame entry rep.runtime.evaluation.heap.ds ss lower upper rep.spare.bounded floor
  have firstRep := runtime_lower_frame_rep (output := input) rep setup.2.1.representation rfl rfl firstFrame
  obtain ⟨headSteps,headReturned,headBios,headCallee,headRep⟩ := headMachine (evlisPrep3 before) setup.2.1 firstRep
  have headPost := evlis_head_return_bridge setup.2.1 headCallee entry ss lower upper
  have headNat : (headReturned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [headPost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have headLower : 514≤(headReturned.regs .sp).toNat := by rw [headNat]; omega
  have headUpper : (headReturned.regs .sp).toNat+3<32768 := by rw [headNat]; omega
  have headCs := (congrFun headPost.segments .cs).trans cs
  have headSs := (congrFun headPost.segments .ss).trans ss
  have headBx := headPost.bx.trans bx
  have tailSetup := evlis_head_to_tail_call setup.2.1 headCallee entry cs ss lower upper headAtomicBelow
  have tailPrep := evlis_tail_prep_execution headPost.representation.heap headPost.code headPost.entry headCs headSs headLower headUpper
  have tailPrepBios := bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift tailPrep.1)) middle.eval.world
  have tailFloor : limit<(headReturned.regs .sp).toNat-2 := by rw [headNat]; omega
  have secondFrame := evlis_tail_prep_runtime_lower_frame headPost.entry headRep.runtime.evaluation.heap.ds headSs
    headLower headUpper headRep.spare.bounded tailFloor
  have secondRep := runtime_lower_frame_rep (output := middle) headRep tailSetup.2.1.representation rfl rfl secondFrame
  obtain ⟨tailSteps,tailReturned,tailBios,tailCallee,tailRep⟩ := tailMachine headReturned headPost tailSetup.2.1 secondRep
  have remainder := evlis_remainder_return_bridge tailSetup.2.1 tailCallee headPost.entry headSs headLower headUpper
  have tailNat : (tailReturned.regs .sp).toNat=(headReturned.regs .sp).toNat := by rw [remainder.stack]
  have cons := evlis_cons_runtime_spare_bios tailRep remainder.savedHead remainder.resultWord remainder.headBound remainder.resultBound
    remainder.code remainder.entry room (remainder.bx.trans headBx)
    ((congrFun remainder.segments .cs).trans headCs) ((congrFun remainder.segments .ss).trans headSs)
    (by rw [tailNat]; omega) (by rw [tailNat]; omega)
  have combined := bios_execution_append prepBios (bios_execution_append headBios
    (bios_execution_append tailPrepBios (bios_execution_append tailBios cons.1)))
  exact ⟨headSteps,tailSteps,evlisCons tailReturned,by simpa only [List.nil_append,List.append_nil] using combined,
    evlis_nonempty_procedure_post headPost remainder cons.2.1 lower upper,cons.2.2⟩

/-- Full concrete Evlis cons case from entry223, including TEST/JZ, both
real calls, and POP/Cons. The original saved tail is passed to the tail IH;
metadata may grow during either child, but the fixed full spare limit is kept. -/
theorem evlis_runtime_cons_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle final : RuntimeEvalState}
    {before : State} {limit : Nat} {items head tail environment headValue tailValues : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (itemsBound : PtrInHeap input.eval.data.next items) (nonNil : items≠.atom 0)
    (itemsWord : before.regs .di=encodePtr items)
    (bx : before.regs .bx=2) (loaded : RuntimeCodeLoaded before) (entry : before.ip=223)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (headAtomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (floor : limit<(before.regs .sp).toNat-4) (room : final.eval.data.next+1<8192)
    (headEval : AssemblyConcrete.Eval readerContext printContext input head environment middle headValue firstEvents)
    (tailEval : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (headMachine : ∀ headEntry : State,
      EvlisHeadPre input.eval (evlisDispatch false before) headEntry items head tail → RuntimeSpareRep input headEntry limit →
      ∃ headSteps headReturned, BiosExecution headSteps headEntry headReturned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval headEntry headReturned headValue ∧ RuntimeSpareRep middle headReturned limit)
    (tailMachine : ∀ headReturned : State,
      EvlisHeadReturnPost input.eval middle.eval (evlisDispatch false before) headReturned tail headValue →
      EvlisTailPre middle.eval headReturned (evlisTailPrep3 headReturned) tail headValue →
      RuntimeSpareRep middle (evlisTailPrep3 headReturned) limit →
      ∃ tailSteps tailReturned, BiosExecution tailSteps (evlisTailPrep3 headReturned) tailReturned
          middle.eval.world final.eval.world secondEvents ∧
        EvlisProcedurePost middle.eval final.eval (evlisTailPrep3 headReturned) tailReturned tailValues ∧
        RuntimeSpareRep final tailReturned limit) :
    ∃ headSteps tailSteps out, BiosExecution (2+(3+(headSteps+(3+(tailSteps+7))))) before out
        input.eval.world final.eval.world (firstEvents++secondEvents) ∧
      EvlisProcedurePost input.eval (runtimeAlloc final headValue tailValues).eval before out (.cell final.eval.data.next) ∧
      RuntimeSpareRep (runtimeAlloc final headValue tailValues) out limit ∧
      AssemblyConcrete.Evlis readerContext printContext input items environment (runtimeAlloc final headValue tailValues)
        (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  have nilBound : PtrInHeap input.eval.data.next (.atom 0) := by change (0 : Nat)<32768; decide
  have nonzero : before.regs .di≠0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective rep.runtime.evaluation.heap.capacity itemsBound nilBound
    rw [show (0 : Word)=BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using itemsWord.symm.trans zero
  have frame := evlis_dispatch_frame false before
  have transfer := evlis_dispatch_tail_frame rep.runtime.evaluation loaded false
  have dispatchRep := runtime_spare_readonly_rep rep transfer.representation frame.memory frame.segments
  have zeroFalse : (evlisTest false before).flags.zero=false := by
    cases flag : (evlisTest false before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((evlis_test_zero false before).mp flag))
  have target : (evlisDispatch false before).ip=227 := by rw [evlis_dispatch_ip false entry,zeroFalse]; rfl
  have dispatchLower : 516≤((evlisDispatch false before).regs .sp).toNat := by rw [congrFun frame.registers .sp]; exact lower
  have dispatchUpper : ((evlisDispatch false before).regs .sp).toNat+1<32768 := by rw [congrFun frame.registers .sp]; exact upper
  have dispatchFloor : limit<((evlisDispatch false before).regs .sp).toNat-4 := by rw [congrFun frame.registers .sp]; exact floor
  have inputBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<((evlisDispatch false before).regs .sp).toNat-4 := by
    intro symbol car cdr found
    rw [congrFun frame.registers .sp]
    exact inputAtomicBelow symbol car cdr found
  have headBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<((evlisDispatch false before).regs .sp).toNat-4 := by
    intro symbol car cdr found
    rw [congrFun frame.registers .sp]
    exact headAtomicBelow symbol car cdr found
  have testCode : RuntimeCodeLoaded (evlisTest false before) := loaded
  have dispatchRuntime : RuntimeCore.Steps 2 before (evlisDispatch false before) :=
    .succ ⟨false,evlis_site_step loaded .test entry false⟩
      (.succ ⟨false,evlis_site_step testCode .empty (evlis_test_ip false entry) false⟩ (.zero _))
  obtain ⟨headSteps,tailSteps,out,bodyBios,bodyPost,outputRep⟩ := evlis_nonempty_runtime_spare_bios_continuation dispatchRep
    itemsCell ((congrFun frame.registers .di).trans itemsWord) ((congrFun frame.registers .bx).trans bx) transfer.code target
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    dispatchLower dispatchUpper inputBelow headBelow dispatchFloor room headMachine tailMachine
  have bios := bios_execution_append (bios_execution_base_steps dispatchRuntime input.eval.world) bodyBios
  exact ⟨headSteps,tailSteps,out,by simpa only [List.nil_append] using bios,
    evlis_dispatch_post_compose rep.runtime.evaluation loaded false bodyPost upper,outputRep,
    AssemblyConcrete.Evlis.cons nonNil itemsCell headEval tailEval⟩

/-- Concrete NIL Evlis is the real four-instruction readonly base case.
Its explicit TEST AF choice changes neither names nor the zero suffix. -/
theorem evlis_runtime_nil_spare_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    (environment : Ptr) (rep : RuntimeSpareRep semantic before limit) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=223) (nil : before.regs .di=0) (auxiliary : Bool) :
    BiosExecution 4 before (evlisNil2 auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvlisProcedurePost semantic.eval semantic.eval before (evlisNil2 auxiliary before) (.atom 0) ∧
      RuntimeSpareRep semantic (evlisNil2 auxiliary before) limit ∧
      AssemblyConcrete.Evlis readerContext printContext semantic (.atom 0) environment semantic (.atom 0) [] := by
  have post := evlis_nil_procedure_post rep.runtime.evaluation loaded nil auxiliary
  have frame := evlis_dispatch_frame auxiliary before
  have represented := runtime_spare_readonly_rep rep post.representation frame.memory frame.segments
  exact ⟨bios_execution_base_steps (evlis_nil_runtime_execution loaded entry nil auxiliary) semantic.eval.world,
    post,represented,AssemblyConcrete.Evlis.nil semantic environment⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_cons_runtime_spare_bios
#print axioms SectorLisp.X86.evlis_nonempty_runtime_spare_bios_continuation
#print axioms SectorLisp.X86.evlis_runtime_cons_bios_of_callees
#print axioms SectorLisp.X86.evlis_runtime_nil_spare_bios
