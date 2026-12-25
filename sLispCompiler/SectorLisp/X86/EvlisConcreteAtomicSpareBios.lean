import SectorLisp.AssemblyConcreteAtomicFrame
import SectorLisp.X86.EvlisRuntimeSpareBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full concrete Evlis cons composition derives middle-state atomic stack
separation from its actual head Eval semantics. Only the initial logical bound,
genuine recursive machine IHs and allocation capacity remain as resources. -/
theorem evlis_concrete_runtime_cons_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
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
  have middleBelow := AssemblyConcrete.eval_atomic_stack_floor headEval inputAtomicBelow
  exact evlis_runtime_cons_bios_of_callees rep itemsCell itemsBound nonNil itemsWord bx loaded entry cs ss lower upper
    inputAtomicBelow middleBelow floor room headEval tailEval headMachine tailMachine

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_concrete_runtime_cons_bios_of_callees
