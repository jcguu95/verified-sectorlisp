import SectorLisp.X86.KeyboardContextTransportKernelCheck
import SectorLisp.X86.EvalGcProcedureFirstReturn

namespace SectorLisp.X86.FirmwareAdmittedCpuHeadDraft

open ContextualFirmwareDesignDraft

/- SOURCE-ONLY draft; no kernel check has been run.
   This is inversion of the same admitted trace, not construction of a new
   firmware body, a chosen auxiliary flag, or a prescribed CPU successor. -/

/-- A recognized runtime instruction excludes the service constructor at
this exact original fetch. The CPU successor, outside-write frame, counts,
world, events, and admitted suffix come from the original observed trace. -/
theorem admitted_until_runtime_cpu_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    {instruction : RuntimeCore.Instruction} {length : Nat}
    (recognized : RuntimeCore.decode (fetch before)=some (instruction,length))
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining middle, count=remaining+1 ∧
      RuntimeCore.Step before middle ∧ OutsideInterpreterWriteFrame before middle ∧
      AdmittedBiosUntil Protected halt remaining middle out world after events := by
  cases run with
  | done stopped => exact False.elim (active stopped)
  | cpu originalActive first frame tail =>
      exact ⟨_,_,rfl,first,frame,tail⟩
  | service originalActive call tail =>
      cases call with
      | run layout decoded valid body service vectorMatches abi frame =>
          have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
          cases same

end SectorLisp.X86.FirmwareAdmittedCpuHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCpuHeadDraft.admitted_until_runtime_cpu_head

namespace SectorLisp.X86.FirmwareAdmittedGcProcedureDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. This leaf consumes the SAME admitted observation.
   It supplies no admitted reference existence or complete evaluator proof. -/
theorem admitted_gc_procedure_observed
    {Protected : Address → Prop} {input current : AssemblyLisp.EvalState}
    {before st actual : State} {root environment : Ptr} {v : Value} {symbolEnd count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (pre : EvalApplicationGcPre input current before st root environment)
    (valid : HeapInvariant current.data.heap current.data.next)
    (value : Represents current.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2)
    (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : current.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, current.atomicFields symbol=some (car,cdr) →
      symbol+3<symbolEnd ∧ OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (floor : symbolEnd≤(st.regs .sp).toNat-4*(v.depth+1))
    (observed : AdmittedBiosUntil Protected
      (fun now => (before.regs .sp).toNat<(now.regs .sp).toNat)
      count st actual world after events) :
    ∃ (r : CopyResult) (steps : Nat),
      copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next root=some r ∧
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated ∧
      PtrInHeap next environment ∧ Represents heap relocated v ∧ HeapInvariant heap next ∧
      C.HeapCollect input.data.next current.data.heap current.data.next root heap next relocated ∧
      count=7+steps ∧ steps=16+23*(r.next-current.data.next) ∧
      count=23+23*(r.next-current.data.next) ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count st actual ∧ BiosExecution count st actual world after events := by
  obtain ⟨r,expected,steps,copied,trace,post,live,tree,logical,allActual,cost,
      stackPrefix,reference,allObserved⟩ :=
    eval_application_gc_first_sp_return pre valid value cs ss es bx forward originalLower
      stack stackUpper capacity fields floor world
  have erased := admitted_until_erases observed
  obtain ⟨countSame,stateSame,worldSame,eventsSame,actualPost⟩ :=
    allObserved count actual after events erased
  have heapValid := copy_compact_heap_invariant copied valid pre.heapOrder
  have models := admitted_until_actual_models observed
  refine ⟨r,steps,copied,actualPost,live,tree,heapValid,logical,countSame,cost,?_,
    worldSame,eventsSame,models.2,models.1⟩
  omega

end SectorLisp.X86.FirmwareAdmittedGcProcedureDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcProcedureDraft.admitted_gc_procedure_observed
