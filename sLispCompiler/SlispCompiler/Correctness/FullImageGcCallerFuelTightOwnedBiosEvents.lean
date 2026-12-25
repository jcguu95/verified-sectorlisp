/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcCallerFuelOwnedEvents
import SlispCompiler.Correctness.FullImageGcFuelTightBiosEvents
import SlispCompiler.Correctness.FullImageGcCallerStagedCpuEvents
import SlispCompiler.Correctness.FullImageGcFuelBiosCpu
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
structure FullImageGcCallerTightEventPost (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before final : InputControl.State Memory) (src h : Heap) (result : CopyResult)
    (mark base steps : Nat) (root : Ptr) (events : List RunControl.Event) : Prop where
  execution : RunControl.Steps environment profiles haltProfile waitProfile
    (.ordinary before) events (.ordinary final)
  trace : SectorLisp.X86.ArchitectureCore.Steps (4+steps) before.bus.machine.arch final.bus.machine.arch
  owned : FullImageGcRecursiveTightOwnedPost image (SectorLisp.X86.gcCall4 before.bus.machine.arch)
    final.bus.machine.arch result.heap mark base base result.next steps result.root
  collect : Collect src mark h root result.heap result.root
  quiet : FullImageGcRecursiveEventQuiet before final
  returned : final.bus.machine.arch.ip = 455
  sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2
  callerWords : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
    offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset

theorem fullCompile_gc_caller_tight_fuel_owned_bios_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base fuel : Nat} {root : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (pre : FullImageGcCallerPre image before.bus.machine.arch h mark base root fuel)
    (sourceChildren : ∀ cell car cdr, src cell = some (car,cdr) →
      SectorLisp.X86.PtrInHeap base car ∧ SectorLisp.X86.PtrInHeap base cdr)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (copyRun : copy src mark fuel h base root = some result)
    (heapRoom : result.next < 8192) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final steps events, FullImageGcCallerTightEventPost image environment profiles haltProfile waitProfile
      before final src h result mark base steps root events ∧
      SectorLisp.X86.RuntimeCore.Steps (4+steps) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4+steps) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      (∀ p : Address, SectorLisp.X86.CollectionOutside before.bus.machine.arch mark result.next fuel p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p) := by
  obtain ⟨middle,callEvents,callRun,callCpu,arch,entry,dx,si,di,ax,sp,memory,world,inputs,queue,cursor,
    ip,returnWord,callerWords,owner,running,previousReset,boundary,idle,acknowledge,unlocked,noNmi,noTrap,
    noGrant,decision⟩ := fullCompile_gc_caller4_staged_cpu_event_refinement profiles haltProfile waitProfile
      compiled pre.runtime pre.cs pre.ip quiet.queue (quiet.cursor.trans pre.ip) quiet.owner platform
      quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge
      quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap pre.staged pre.code
      pre.data pre.ss pre.rootWord pre.rootBound pre.savedMark (by have := pre.stackBudget.entryFloor; omega)
      (by have := pre.stackUpper; omega)
  have callCore := SectorLisp.X86.ArchitectureCore.base_steps_lift callCpu
  have callBios := SectorLisp.X86.bios_execution_base_steps callCpu biosWorld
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
  obtain ⟨final,steps,gcEvents,post,gcBios,fuelFrame⟩ := fullImageGcFuelMachineTightBiosEventRefines biosWorld profiles haltProfile waitProfile compiled
    fuel sourceChildren closed copyRun agree entry middleBx (si.trans pre.staged.frontier) middleDirection
    budget heapRoom (by have := pre.staticBound; have := pre.staged.order; omega) platform middleQuiet
  have finalQuiet := post.quiet
  have totalQuiet : FullImageGcRecursiveEventQuiet before final :=
    { finalQuiet with inputs := finalQuiet.inputs.trans inputs }
  have finalSp := post.owned.post.sp
  rw [sp] at finalSp
  refine ⟨final,steps,_,⟨RunControl.steps_trans callRun post.execution,
    fullImageGcArchitectureCore_steps_trans callCore post.owned.post.trace,?_,post.collect,totalQuiet,
    post.owned.post.returned.trans returnWord,finalSp,?_⟩,
    fullImageGc_silent_bios_cpu (fullImageGc_bios_silent_trans callBios gcBios),
    fullImageGc_bios_silent_trans callBios gcBios,?_⟩
  · simpa only [arch] using post.owned
  · intro offset above below
    exact (post.callerWord entry.stackSegment (by rw [sp]; omega) below).trans (callerWords offset above below)
  · apply fullImageGc_call_fuel_memory_frame pre.ss (by have := pre.stackUpper; omega) pre.ip
      pre.staged.order post.owned.post.nextLower
    simpa only [arch] using fuelFrame

end SlispCompiler.Correctness
