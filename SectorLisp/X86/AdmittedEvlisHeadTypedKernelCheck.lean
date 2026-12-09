import SectorLisp.X86.RuntimeChildCallEntry
import SectorLisp.X86.EvlisDispatchFrames
import SectorLisp.X86.EvlisRuntimeLowerFrames
import SectorLisp.X86.RuntimeStackRoom

namespace SectorLisp.X86.FirmwareAdmittedEvlisHeadTypedDraft

/- NONIMPORT / SOURCE_ONLY. Original parent resources produce the actual
head setup at any TEST auxiliary. No callee execution or post is supplied. -/
theorem runtime_evlis_nonempty_actual_head_setup
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {limit headReserve tailReserve : Nat}
    {items head tail environment : Ptr} (auxiliary : Bool)
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0) :
    RuntimeCodeLoaded (evlisDispatch auxiliary before) ∧
    (evlisDispatch auxiliary before).ip=227 ∧
    RuntimeCallPre input (evlisDispatch auxiliary before) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment ∧
    EvlisHeadPre input.eval (evlisDispatch auxiliary before)
      (evlisPrep3 (evlisDispatch auxiliary before)) items head tail ∧
    RuntimeSpareRep input (evlisPrep3 (evlisDispatch auxiliary before)) limit ∧
    RuntimeEvalEntry input (evlisPrep3 (evlisDispatch auxiliary before)) limit headReserve head environment ∧
    ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
    (evlisDispatch auxiliary before).regs .sp=before.regs .sp := by
  have nonzero : before.regs .di≠0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective parent.representation.runtime.evaluation.heap.capacity parent.argumentsBound
      (show PtrInHeap input.eval.data.next (.atom 0) from by change (0 : Nat)<32768; decide)
    rw [show (0 : Word)=BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using parent.argumentsWord.symm.trans zero
  have frame := evlis_dispatch_frame auxiliary before
  have dispatchCode : RuntimeCodeLoaded (evlisDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using parent.code index inside
  have zeroFalse : (evlisTest auxiliary before).flags.zero=false := by
    cases flag : (evlisTest auxiliary before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((evlis_test_zero auxiliary before).mp flag))
  have dispatchIp : (evlisDispatch auxiliary before).ip=227 := by
    rw [evlis_dispatch_ip auxiliary parent.entry,zeroFalse]
    rfl
  have dispatchSp := congrFun frame.registers .sp
  have transfer := evlis_dispatch_tail_frame parent.representation.runtime.evaluation parent.code auxiliary
  have dispatchRep := runtime_spare_readonly_rep parent.representation transfer.representation frame.memory frame.segments
  have stack : (evlisDispatch auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using dispatchSp
  have room := runtime_stack_room_child parent.room (offset := 0)
    (childReserve := AssemblyConcrete.evlisStackReserve headReserve tailReserve) (by omega) stack rfl
  have call := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatchRep room dispatchCode frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  have setup := evlis_head_entry dispatchRep.runtime.evaluation itemsCell
    ((congrFun frame.registers .di).trans parent.argumentsWord) call.bx dispatchCode dispatchIp call.cs call.ss
    floor.1 call.room.upper floor.2.2
  have lowerFrame := evlis_prep_runtime_lower_frame dispatchIp dispatchRep.runtime.evaluation.heap.ds call.ss
    floor.1 call.room.upper dispatchRep.spare.bounded floor.2.1
  have headRep := runtime_lower_frame_rep (output := input) dispatchRep setup.2.1.representation rfl rfl lowerFrame
  have childEntry := evlis_head_runtime_call_entry call headRep setup.2.1
  have firstNat : ((evlisDispatch auxiliary before).regs .sp-2).toNat=
      ((evlisDispatch auxiliary before).regs .sp).toNat-2 := by
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat ((evlisDispatch auxiliary before).regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : ((evlisDispatch auxiliary before).regs .sp-2-2).toNat=
      ((evlisDispatch auxiliary before).regs .sp-2).toNat-2 := by
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat ((evlisDispatch auxiliary before).regs .sp-2) 2
        (by rw [firstNat]; have lower := floor.1; omega)
  have childNat : ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat=
      (before.regs .sp).toNat-4 := by
    rw [setup.2.1.stack,secondNat,firstNat,dispatchSp]
    have lower := floor.1
    omega
  exact ⟨dispatchCode,dispatchIp,call,setup.2.1,headRep,childEntry,childNat,dispatchSp⟩

end SectorLisp.X86.FirmwareAdmittedEvlisHeadTypedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisHeadTypedDraft.runtime_evlis_nonempty_actual_head_setup
