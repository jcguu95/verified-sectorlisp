import SlispCompiler.Correctness.FullImageGcCallerOwnedEvents
import SlispCompiler.Correctness.FullImageGcMoveFreshExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Successful source copying preserves the old closed prefix of the staged
heap. This is derived from the source-copy frame, not an output assumption. -/
theorem fullImageGc_copy_staged_oldClosed {st : SectorLisp.X86.State}
    {src h : Heap} {mark base next fuel : Nat} {root : Ptr} {result : CopyResult}
    (heap : SectorLisp.X86.StagedHeap st h mark base next)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (copyRun : copy src mark fuel h next root = some result) : OldClosed result.heap mark := by
  have hClosed := SectorLisp.X86.source_closed_of_agreement heap.order closed agree
  have frame := SectorLisp.X86.copy_source_prefix_frame copyRun
    (SectorLisp.X86.stagedHeap_regionClosed heap hClosed) heap.order heap.lower
  have nextAgree : OldAgree src result.heap base := by
    intro cell old
    exact (frame cell old).trans (agree cell old)
  exact SectorLisp.X86.source_closed_of_agreement heap.order closed nextAgree

/-- Continuation resources of the actual enclosing caller. GC's consumed
mark slot is excluded; the saved DX and all higher caller words survive. -/
structure FullImageGcCallerContinuationFrame (before final : ArchitecturalState) : Prop where
  segments : final.segments = before.segments
  direction : final.flags.direction = before.flags.direction
  bx : final.regs .bx = before.regs .bx
  bp : final.regs .bp = before.regs .bp
  callerWords : ∀ offset : Word, (before.regs .sp).toNat + 2 ≤ offset.toNat →
    offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- The enclosing actual caller, recursive collector and fresh eight-step
move form one legal event execution. The compacted heap, renumbered source
root, saved DX and actual caller return all refer to that SAME endpoint.
Source-copy success and concrete environment/resource bounds remain inputs. -/
theorem fullCompile_gc_caller_move_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base fuel : Nat} {root : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (pre : FullImageGcCallerPre image before.bus.machine.arch h mark base root fuel)
    (sourceChildren : ∀ cell car cdr, src cell = some (car,cdr) →
      SectorLisp.X86.PtrInHeap base car ∧ SectorLisp.X86.PtrInHeap base cdr)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (copyRun : copy src mark fuel h base root = some result)
    (heapRoom : result.next+1 < 8192) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final steps events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4+steps+8) before.bus.machine.arch final.bus.machine.arch ∧
      Collect src mark h root result.heap result.root ∧
      SectorLisp.X86.MachineHeap final.bus.machine.arch
        (C.compactHeap result.heap mark base (result.next-base)) (mark+(result.next-base)) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr (mapPtr (C.renumber mark base) result.root) ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch := by
  obtain ⟨middle,steps,gcEvents,post⟩ := fullCompile_gc_caller_owned_event_refinement profiles haltProfile waitProfile
    compiled pre sourceChildren closed agree copyRun heapRoom platform quiet
  have count : base+(result.next-base) = result.next := by have := post.owned.post.nextLower; omega
  have heap : SectorLisp.X86.StagedHeap middle.bus.machine.arch result.heap mark base (base+(result.next-base)) := by
    rw [count]; exact post.owned.post.staged
  have resultClosed := fullImageGc_copy_staged_oldClosed pre.staged closed agree copyRun
  have segments : middle.bus.machine.arch.segments = before.bus.machine.arch.segments :=
    post.owned.post.segments.trans (SectorLisp.X86.gc_call_segments _)
  have cs := (congrFun segments .cs).trans pre.cs
  have es := (congrFun segments .es).trans pre.es
  have ss := (congrFun segments .ss).trans pre.ss
  have si : middle.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base := by
    rw [post.owned.post.registers .si (by decide) (by decide) (by decide) (by decide),SectorLisp.X86.gc_call_regs]
    exact pre.staged.frontier
  have dx : middle.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark := by
    rw [post.owned.post.registers .dx (by decide) (by decide) (by decide) (by decide),SectorLisp.X86.gc_call_regs]
    exact pre.savedMark
  have direction : middle.bus.machine.arch.flags.direction = false := by
    rw [post.owned.post.direction,SectorLisp.X86.gc_call_direction]; exact pre.direction
  have originalUpper := pre.stackUpper
  have spNat : (middle.bus.machine.arch.regs .sp).toNat = (before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [post.sp]; change ((before.bus.machine.arch.regs .sp).toNat+2)%65536 = _; omega
  obtain ⟨final,moveEvents,moveRun,moveCore,moveArch,machineHeap,runtime,code,data,returned,saved,sp,ax,
    world,inputs,queue,cursor,quietFinal,moveFrame⟩ := fullCompile_gc_move8_fresh_staged_event_refinement profiles haltProfile waitProfile
      compiled post.owned.post.runtimeWrites cs post.returned post.quiet.queue (post.quiet.cursor.trans post.returned)
      post.quiet.owner platform post.quiet.world post.quiet.running post.quiet.noReset post.quiet.previousReset
      post.quiet.boundary post.quiet.idle post.quiet.acknowledge post.quiet.decision post.quiet.unlocked post.quiet.noGrant
      post.quiet.noNmi post.quiet.noIntr post.quiet.noTrap direction heap resultClosed post.owned.post.nativeCode
      post.owned.dataBytes es ss si dx (by rw [spNat]; omega) pre.staticBound
  have rootWord := ax.trans post.owned.post.rootWord
  have returnOffset : middle.bus.machine.arch.regs .sp+2 = before.bus.machine.arch.regs .sp+4 := by
    rw [post.sp,BitVec.add_assoc]; rfl
  have savedNat : (before.bus.machine.arch.regs .sp+2).toNat = (before.bus.machine.arch.regs .sp).toNat+2 := by
    change ((before.bus.machine.arch.regs .sp).toNat+2)%65536 = _; omega
  have returnNat : (before.bus.machine.arch.regs .sp+4).toNat = (before.bus.machine.arch.regs .sp).toNat+4 := by
    change ((before.bus.machine.arch.regs .sp).toNat+4)%65536 = _; omega
  rw [returnOffset] at returned
  have finalReturn := returned.trans (post.callerWords _ (by rw [returnNat]; omega) (by rw [returnNat]; omega))
  rw [post.sp] at saved sp
  have finalSaved := saved.trans (post.callerWords _ (by rw [savedNat]; omega) (by rw [savedNat]; omega))
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 := by
    rw [sp,BitVec.add_assoc]; rfl
  have preservedRegister (r : Reg) (cx : r ≠ .cx) (dx : r ≠ .dx) (di : r ≠ .di) (si : r ≠ .si) (sp : r ≠ .sp)
      (ax : r ≠ .ax) : final.bus.machine.arch.regs r = before.bus.machine.arch.regs r := by
    rw [moveFrame.registers r cx dx di si sp,post.owned.post.registers r ax di sp cx,SectorLisp.X86.gc_call_regs]
    cases r <;> first | rfl | contradiction
  have continuation : FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch := {
    segments := moveFrame.segments.trans segments
    direction := moveFrame.direction.trans (post.owned.post.direction.trans (SectorLisp.X86.gc_call_direction _))
    bx := preservedRegister .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bp := preservedRegister .bp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    callerWords := fun offset above below => (moveFrame.callerWords offset below).trans (post.callerWords offset above below) }
  exact ⟨final,steps,_,RunControl.steps_trans post.execution moveRun,
    fullImageGcArchitectureCore_steps_trans post.trace moveCore,post.collect,machineHeap,runtime,code,data,
    rootWord,finalReturn,finalSaved,finalSp,world,inputs.trans post.quiet.inputs,queue,cursor,{ quietFinal with inputs := quietFinal.inputs.trans post.quiet.inputs },continuation⟩

end SlispCompiler.Correctness
