import SlispCompiler.Correctness.FullImageGcCallerMoveEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Source copying preserves the allocation invariant. Each fresh parent is
allocated only after both recursively copied roots are live below its frontier. -/
theorem fullImageGc_copy_heapInvariant {src h : Heap} {mark base next fuel : Nat}
    {root : Ptr} {result : CopyResult}
    (run : copy src mark fuel h next root = some result)
    (region : C.RegionClosed h mark base next) (order : mark ≤ base) (lower : base ≤ next)
    (valid : HeapInvariant h next) : HeapInvariant result.heap result.next := by
  induction fuel generalizing h next root result with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases root with
    | atom s => simp only [copy,Option.some.injEq] at run; cases run; exact valid
    | cell a =>
      by_cases old : a < mark
      · simp only [copy,if_pos old,Option.some.injEq] at run; cases run; exact valid
      · cases source : src a with
        | none => simp [copy,old,source] at run
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          cases carRun : copy src mark fuel h next car with
          | none => simp [copy,old,source,carRun] at run
          | some rp =>
            cases cdrRun : copy src mark fuel rp.heap rp.next cdr with
            | none => simp [copy,old,source,carRun,cdrRun] at run
            | some rq =>
              by_cases guard : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy,if_neg old,source,carRun,cdrRun,if_pos guard,Option.some.injEq] at run
                cases run
                obtain ⟨carLower,carRegion,carAllowed⟩ := C.copy_region_invariant carRun region order lower
                obtain ⟨cdrLower,cdrRegion,cdrAllowed⟩ := C.copy_region_invariant cdrRun carRegion order (by omega)
                have cdrValid := ih cdrRun carRegion (by omega) (ih carRun region lower valid)
                exact heapInvariant_write cdrValid
                  (C.allowed_oldPtr order (by omega) (C.allowed_mono cdrLower carAllowed))
                  (C.allowed_oldPtr order (by omega) cdrAllowed)
              · simp [copy,old,source,carRun,cdrRun,guard] at run

/-- Representation and a finite tree-size budget construct source-copy
success and its capacity bound, then the actual caller/GC/move execution.
The moved machine root represents the original Lisp value and the resulting
heap retains the evaluator's allocation invariant. -/
theorem fullCompile_gc_caller_value_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {h : Heap} {mark base fuel : Nat} {root : Ptr} {value : Value}
    {before : InputControl.State Memory}
    (pre : FullImageGcCallerPre image before.bus.machine.arch h mark base root fuel)
    (valid : HeapInvariant h base) (represents : Represents h root value)
    (depth : value.depth < fuel) (heapBudget : base+value.cells+1 < 8192)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ result final steps events,
      copy h mark fuel h base root = some result ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4+steps+8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.MachineHeap final.bus.machine.arch
        (C.compactHeap result.heap mark base (result.next-base)) (mark+(result.next-base)) ∧
      HeapInvariant (C.compactHeap result.heap mark base (result.next-base)) (mark+(result.next-base)) ∧
      Represents (C.compactHeap result.heap mark base (result.next-base))
        (mapPtr (C.renumber mark base) result.root) value ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr (mapPtr (C.renumber mark base) result.root) ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch := by
  obtain ⟨result,copyRun,lower,upper,fresh⟩ := copy_complete represents valid.fresh pre.staged.order depth
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨final,steps,events,run,core,collect,machineHeap,runtime,code,data,ax,ip,dx,sp,world,inputs,queue,cursor,quietFinal,continuation⟩ :=
    fullCompile_gc_caller_move_event_refinement profiles haltProfile waitProfile compiled pre
      pre.staged.children closed (fun _ _ => rfl) copyRun (by omega) platform quiet
  obtain ⟨_,region,_⟩ := C.copy_region_invariant copyRun (C.regionClosed_initial closed) pre.staged.order (Nat.le_refl _)
  have resultValid := fullImageGc_copy_heapInvariant copyRun (C.regionClosed_initial closed) pre.staged.order (Nat.le_refl _) valid
  have tree := C.copy_region_represents closed pre.staged.order copyRun represents
  have preserved := C.compactHeap_represents pre.staged.order resultValid.ordered tree
  have count : base+(result.next-base) = result.next := by omega
  have compactValid := C.compactHeap_invariant (count := result.next-base) pre.staged.order
    (by rw [count]; exact resultValid) (by rw [count]; exact region)
  exact ⟨result,final,steps,events,copyRun,run,core,machineHeap,compactValid,preserved,ax,ip,dx,sp,
    runtime,code,data,world,inputs,queue,cursor,quietFinal,continuation⟩

end SlispCompiler.Correctness
