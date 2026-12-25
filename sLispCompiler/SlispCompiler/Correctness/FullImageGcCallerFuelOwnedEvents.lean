import SlispCompiler.Correctness.FullImageGcCallerOwnedEvents
import SlispCompiler.Correctness.FullImageGcFuelEventInduction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual CALL store and fuel-indexed recursive memory frame yield
the enclosing collection footprint, excluding its consumed mark slot. -/
theorem fullImageGc_call_fuel_memory_frame {before final : SectorLisp.X86.State}
    {mark base next fuel : Nat} (ss : before.segments .ss = 0x7c0)
    (upper : (before.regs .sp).toNat+1 < 32768) (ip : before.ip = 448)
    (order : mark ≤ base) (lower : base ≤ next)
    (frame : ∀ p : Address, SectorLisp.X86.GcOutside (SectorLisp.X86.gcCall4 before) base next fuel p →
      final.memory p = (SectorLisp.X86.gcCall4 before).memory p) :
    ∀ p : Address, SectorLisp.X86.CollectionOutside before mark next fuel p → final.memory p = before.memory p := by
  let address := SectorLisp.X86.physical (before.segments .ss) (before.regs .sp)
  have point : address.toNat = 31744+(before.regs .sp).toNat := by
    change (SectorLisp.X86.physical (before.segments .ss) (before.regs .sp)).toNat = _
    rw [ss,SectorLisp.X86.physical_boot_toNat]
  have nextByte : (address+1).toNat = address.toNat+1 := SectorLisp.X86.address_next_toNat (by omega)
  intro p outside
  have gcOutside : SectorLisp.X86.GcOutside (SectorLisp.X86.gcCall4 before) base next fuel p := by
    unfold SectorLisp.X86.GcOutside SectorLisp.X86.CollectionOutside at *
    simp only [SectorLisp.X86.gc_call_regs]
    rcases outside with low | middle | high
    · exact Or.inl low
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inr high)
  rw [frame p gcOutside,SectorLisp.X86.gc_call_memory before ip]
  apply SectorLisp.X86.write16_frame
  · intro equal
    have number : p.toNat = address.toNat := congrArg BitVec.toNat equal
    unfold SectorLisp.X86.CollectionOutside at outside
    rcases outside with low | middle | high <;> omega
  · intro equal
    have number : p.toNat = (address+1).toNat := congrArg BitVec.toNat equal
    rw [nextByte] at number
    unfold SectorLisp.X86.CollectionOutside at outside
    rcases outside with low | middle | high <;> omega

/-- Apply the all-fuel event induction to the entry produced by the real
CALL, and compose the SAME histories. The return455 is derived from its
actual stack write; no additional RET is appended. -/
theorem fullCompile_gc_caller_fuel_owned_event_refinement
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
      before final src h result mark base steps root events ∧
      (∀ p : Address, SectorLisp.X86.CollectionOutside before.bus.machine.arch mark result.next fuel p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p) := by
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
  obtain ⟨final,steps,gcEvents,post,fuelFrame⟩ := fullImageGcFuelMachineEventRefines profiles haltProfile waitProfile compiled
    fuel sourceChildren closed copyRun agree entry middleBx (si.trans pre.staged.frontier) middleDirection
    budget heapRoom (by have := pre.staticBound; have := pre.staged.order; omega) platform middleQuiet
  have finalQuiet := post.quiet
  have totalQuiet : FullImageGcRecursiveEventQuiet before final :=
    { finalQuiet with inputs := finalQuiet.inputs.trans inputs }
  have finalSp := post.owned.post.sp
  rw [sp] at finalSp
  refine ⟨final,steps,_,⟨RunControl.steps_trans callRun post.execution,
    fullImageGcArchitectureCore_steps_trans callCore post.owned.post.trace,?_,post.collect,totalQuiet,
    post.owned.post.returned.trans returnWord,finalSp,?_⟩,?_⟩
  · simpa only [arch] using post.owned
  · intro offset above below
    exact (post.callerWord entry.stackSegment (by rw [sp]; omega) below).trans (callerWords offset above below)
  · apply fullImageGc_call_fuel_memory_frame pre.ss (by have := pre.stackUpper; omega) pre.ip
      pre.staged.order post.owned.post.nextLower
    simpa only [arch] using fuelFrame

end SlispCompiler.Correctness
