import SlispCompiler.Correctness.FullImageGcCallerEventRefinement
import SlispCompiler.Correctness.FullImageGcEventOwnedInduction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Concrete resources at the enclosing raw448 caller. The stack contains
the consumed mark, saved DX and actual caller return in successive words.
No recursive machine history or expected return455 is an input. -/
structure FullImageGcCallerPre (image : Image) (st : SectorLisp.X86.State)
    (h : Heap) (mark base : Nat) (root : Ptr) (fuel : Nat) : Prop where
  staged : SectorLisp.X86.StagedHeap st h mark base base
  runtime : RuntimePatchesLoaded image st
  code : CodeBytesLoaded image st
  data : DataBytesLoaded image st
  cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment
  ip : st.ip = 448
  ss : st.segments .ss = 0x7c0
  es : st.segments .es = 0x7c0
  rootWord : st.regs .ax = SectorLisp.X86.encodePtr root
  rootBound : SectorLisp.X86.PtrInHeap base root
  savedMark : SectorLisp.X86.loadWord st .ss (st.regs .sp) = SectorLisp.X86.encodeCell mark
  bx : st.regs .bx = 2
  direction : st.flags.direction = false
  stackBudget : FullImageGcRecursiveStackBudget fuel st
  stackUpper : (st.regs .sp).toNat+5 < 32768
  staticBound : image.initialHeap.size ≤ mark

/-- One actual caller/collector witness retains the recursive owned post,
real455, dispatcher resources, and the caller words above the CALL slot. -/
structure FullImageGcCallerEventPost (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before final : InputControl.State Memory) (src h : Heap) (result : CopyResult)
    (mark base steps : Nat) (root : Ptr) (events : List RunControl.Event) : Prop where
  execution : RunControl.Steps environment profiles haltProfile waitProfile
    (.ordinary before) events (.ordinary final)
  trace : SectorLisp.X86.ArchitectureCore.Steps (4+steps) before.bus.machine.arch final.bus.machine.arch
  owned : FullImageGcRecursiveOwnedPost image (SectorLisp.X86.gcCall4 before.bus.machine.arch)
    final.bus.machine.arch result.heap mark base base result.next steps result.root
  collect : Collect src mark h root result.heap result.root
  quiet : FullImageGcRecursiveEventQuiet before final
  returned : final.bus.machine.arch.ip = 455
  sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2
  callerWords : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
    offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset

/-- Apply the all-fuel event induction to the entry produced by the real
CALL, and compose the SAME histories. The return455 is derived from its
actual stack write; no additional RET is appended. -/
theorem fullCompile_gc_caller_owned_event_refinement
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
    ∃ final steps events, FullImageGcCallerEventPost image environment profiles haltProfile waitProfile
      before final src h result mark base steps root events := by
  obtain ⟨middle,callEvents,callRun,callCore,arch,entry,dx,si,di,ax,sp,memory,world,inputs,queue,cursor,
    ip,returnWord,callerWords,owner,running,previousReset,boundary,idle,acknowledge,unlocked,noNmi,noTrap,
    noGrant,decision⟩ := fullCompile_gc_caller4_staged_event_refinement profiles haltProfile waitProfile
      compiled pre.runtime pre.cs pre.ip quiet.queue (quiet.cursor.trans pre.ip) quiet.owner platform
      quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge
      quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap pre.staged pre.code
      pre.data pre.ss pre.rootWord pre.rootBound pre.savedMark (by have := pre.stackBudget.entryFloor; omega)
      (by have := pre.stackUpper; omega)
  have middleBx : middle.bus.machine.arch.regs .bx = 2 := by
    rw [arch,SectorLisp.X86.gc_call_regs]; exact pre.bx
  have middleDirection : middle.bus.machine.arch.flags.direction = false := by
    rw [arch,SectorLisp.X86.gc_call_direction]; exact pre.direction
  have budget : FullImageGcRecursiveStackBudget fuel middle.bus.machine.arch := by
    unfold FullImageGcRecursiveStackBudget at *; rw [sp]; exact pre.stackBudget
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle :=
    ⟨world,rfl,queue,cursor.trans ip.symm,owner,running,(congrArg Inputs.reset inputs).trans quiet.noReset,
      previousReset,boundary,idle,acknowledge,unlocked,noNmi,(congrArg Inputs.intr inputs).trans quiet.noIntr,
      noTrap,noGrant,decision⟩
  obtain ⟨final,steps,gcEvents,post⟩ := fullImageGcMachineEventRefines profiles haltProfile waitProfile compiled
    fuel sourceChildren closed copyRun agree entry middleBx (si.trans pre.staged.frontier) middleDirection
    budget heapRoom (by have := pre.staticBound; have := pre.staged.order; omega) platform middleQuiet
  have finalQuiet := post.quiet
  have totalQuiet : FullImageGcRecursiveEventQuiet before final :=
    { finalQuiet with inputs := finalQuiet.inputs.trans inputs }
  have finalSp := post.owned.post.sp
  rw [sp] at finalSp
  refine ⟨final,steps,_,RunControl.steps_trans callRun post.execution,
    fullImageGcArchitectureCore_steps_trans callCore post.owned.post.trace,?_,post.collect,totalQuiet,
    post.owned.post.returned.trans returnWord,finalSp,?_⟩
  · simpa only [arch] using post.owned
  · intro offset above below
    exact (post.callerWord entry.stackSegment (by rw [sp]; omega) below).trans (callerWords offset above below)

end SlispCompiler.Correctness
