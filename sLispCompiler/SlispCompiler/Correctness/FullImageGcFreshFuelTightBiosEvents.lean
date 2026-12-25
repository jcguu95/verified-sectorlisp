/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcFuelChildrenTightBiosEvents
import SlispCompiler.Correctness.FullImageGcRecursiveTightEventPost
import SlispCompiler.Correctness.FullImageGcFuelParentBytes
import SlispCompiler.Correctness.FullImageGcFinishPointerBiosEvents
import SlispCompiler.Correctness.FullImageFreshGcOwnedParent

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

private theorem gcEvent_memory_caller_word {before final : SectorLisp.X86.State}
    {initialNext finalNext count : Nat} (segments : final.segments = before.segments)
    (outside : ∀ p : Address, SectorLisp.X86.GcOutside before initialNext finalNext count p → final.memory p = before.memory p)
    (ss : before.segments .ss = 0x7c0) (upper : (before.regs .sp).toNat+1 < 32768) :
    SectorLisp.X86.loadWord final .ss (before.regs .sp) = SectorLisp.X86.loadWord before .ss (before.regs .sp) := by
  let p := SectorLisp.X86.physical (before.segments .ss) (before.regs .sp)
  have point : p.toNat = 31744+(before.regs .sp).toNat := by
    change (SectorLisp.X86.physical (before.segments .ss) (before.regs .sp)).toNat = _
    rw [ss,SectorLisp.X86.physical_boot_toNat]
  have next : (p+1).toNat = p.toNat+1 := SectorLisp.X86.address_next_toNat (by omega)
  change SectorLisp.X86.read16 final.memory (SectorLisp.X86.physical (final.segments .ss) (before.regs .sp)) = SectorLisp.X86.read16 before.memory p
  rw [segments]
  change SectorLisp.X86.read16 final.memory p = SectorLisp.X86.read16 before.memory p
  unfold SectorLisp.X86.read16
  rw [outside p (Or.inr (Or.inl ⟨by omega,by omega⟩)),outside (p+1) (Or.inr (Or.inl ⟨by omega,by omega⟩))]

/-- Both strict predecessor-fuel children and the actual nineteen-step finish
construct one event-owned fresh source result, including the updated staged
heap and all caller/outside-byte resources. No successful history is an input. -/
theorem fullImageGc_fresh_tight_fuel_owned_bios_event_from_run
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base nextCell fuel a returnIp : Nat} {car cdr : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (notOld : ¬ a < mark) (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h nextCell (.cell a) = some result)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      SectorLisp.X86.PtrInHeap base p ∧ SectorLisp.X86.PtrInHeap base q)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell (.cell a) returnIp)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (heapRoom : result.next < 8192) (staticBound : image.initialHeap.size ≤ base)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before)
    (ih : FullImageGcFuelMachineBiosEventRefinesAt image environment profiles haltProfile waitProfile biosWorld fuel) :
    ∃ final steps events,
      FullImageGcRecursiveTightEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next steps (.cell a) result.root events ∧
      SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      (∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next (fuel+1) p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p) := by
  obtain ⟨rp,rq,carBefore,afterCar,cdrBefore,afterCdr,carSteps,cdrSteps,prefixEvents,carEvents,cdrPrefixEvents,cdrEvents,
    carRun,cdrRun,freshCell,nextFresh,resultEq,rawRun,rawCore,rawBios,carPost,transport,cdrPost,prefixFrame,childArch,rawInputs,rawIp,rawSp,carFuelFrame,cdrFuelFrame⟩ :=
      fullImageGc_fresh_children_tight_fuel_owned_bios_event_from_ih biosWorld profiles haltProfile waitProfile compiled notOld source copyRun
        sourceChildren closed agree pre bx si direction stackBudget heapRoom staticBound platform quiet ih
  have parentFloor : 16420 ≤ (before.bus.machine.arch.regs .sp).toNat := by
    unfold FullImageGcRecursiveStackBudget at stackBudget; omega
  have rawNat : (afterCdr.bus.machine.arch.regs .sp).toNat = (before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [rawSp]; exact SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have floor : 16416 ≤ (afterCdr.bus.machine.arch.regs .sp).toNat := by rw [rawNat]; omega
  have upper : (afterCdr.bus.machine.arch.regs .sp).toNat+3 < 32768 := by
    rw [rawNat]; have := pre.stackUpper; omega
  have cs := (congrFun cdrPost.owned.post.segments .cs).trans transport.entry.codeSegment
  have ss := (congrFun cdrPost.owned.post.segments .ss).trans transport.entry.stackSegment
  have finishBx := (cdrPost.owned.post.registers .bx (by decide) (by decide) (by decide) (by decide)).trans transport.bx
  have finishSi := (cdrPost.owned.post.registers .si (by decide) (by decide) (by decide) (by decide)).trans transport.si
  have finishDx := (cdrPost.owned.post.registers .dx (by decide) (by decide) (by decide) (by decide)).trans transport.entry.markWord
  have finishStatic : image.initialHeap.size ≤ rq.next := by have := cdrPost.owned.post.staged.lower; omega
  have rawQuiet := cdrPost.quiet
  obtain ⟨target,allocation,final,finishEvents,found,finishRun,finishCore,finishBios,pairMemory,frontier,rootWord,di,sp,registers,
    segments,df,ip,queue,cursor,callers,runtime,code,data,world,owner,running,noReset,previousReset,boundary,idle,acknowledge,
    unlocked,noNmi,noIntr,noTrap,noGrant,decision,memory,inputs⟩ :=
      fullCompile_gc_finish19_pointer_bios_event_execution biosWorld profiles haltProfile waitProfile compiled cdrPost.owned.post.runtimeWrites
        cdrPost.owned.post.nativeCode cdrPost.owned.dataBytes cs rawIp cdrPost.owned.post.staged ss floor upper finishBx
        finishStatic cdrPost.owned.heapRoom finishSi finishDx rawQuiet.queue (rawQuiet.cursor.trans rawIp) rawQuiet.owner
        platform rawQuiet.world rawQuiet.running rawQuiet.noReset rawQuiet.previousReset rawQuiet.boundary rawQuiet.idle
        rawQuiet.acknowledge rawQuiet.decision rawQuiet.unlocked rawQuiet.noGrant rawQuiet.noNmi rawQuiet.noIntr rawQuiet.noTrap
  have cdrCanonical : FullImageGcRecursiveOwnedPost image (SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch)
      afterCdr.bus.machine.arch rq.heap mark base rp.next rq.next cdrSteps rq.root := by
    simpa only [childArch] using cdrPost.owned
  have transportCanonical : FullImageGcCdrRawTransport image afterCar.bus.machine.arch
      (SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch) src rp.heap mark base rp.next rp.root cdr := by
    simpa only [childArch] using transport
  have stage := cdrCanonical.finish_event_memory_staged transportCanonical cdrRun memory segments frontier
  let count := 11+carSteps+3+cdrSteps+19
  have outsideCanonical := FullImageGcRecursivePost.freshParent_outside prefixFrame pre.stackSegment parentFloor
    pre.stackUpper carPost.owned.post transportCanonical cdrCanonical (target := target)
  have outside : ∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next count p →
      final.bus.machine.arch.memory p = before.bus.machine.arch.memory p := by
    rw [resultEq]
    intro p condition
    exact (congrFun memory p).trans (outsideCanonical p condition)
  have cdrFuelCanonical : ∀ p : Address,
      SectorLisp.X86.GcOutside (SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch) rp.next rq.next fuel p →
      afterCdr.bus.machine.arch.memory p = (SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch).memory p := by
    simpa only [childArch] using cdrFuelFrame
  have fuelOutsideCanonical := FullImageGcRecursivePost.freshParent_fuel_outside prefixFrame pre.stackSegment
    parentFloor pre.stackUpper carPost.owned.post transportCanonical cdrCanonical carFuelFrame cdrFuelCanonical (target := target)
  have fuelOutside : ∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next (fuel+1) p →
      final.bus.machine.arch.memory p = before.bus.machine.arch.memory p := by
    rw [resultEq]
    intro p condition
    exact (congrFun memory p).trans (fuelOutsideCanonical p condition)
  have finalSegments : final.bus.machine.arch.segments = before.bus.machine.arch.segments := by
    rw [segments,cdrPost.owned.post.segments,childArch,SectorLisp.X86.gc_cdr_segments,
      carPost.owned.post.segments,prefixFrame.segments]
  have finalDirection : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction := by
    rw [df,cdrPost.owned.post.direction,childArch,SectorLisp.X86.gc_cdr_direction,
      carPost.owned.post.direction,prefixFrame.direction]
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 := by
    rw [sp,rawSp]
    rw [show (4 : Word) = (2 : Word)+2 by decide,← BitVec.add_assoc,BitVec.sub_add_cancel]
  have finalRegisters (r : Reg) (notAx : r ≠ .ax) (notDi : r ≠ .di) (notSp : r ≠ .sp) (notCx : r ≠ .cx) :
      final.bus.machine.arch.regs r = before.bus.machine.arch.regs r := by
    have cdrRegister : cdrBefore.bus.machine.arch.regs r = afterCar.bus.machine.arch.regs r := by
      rw [childArch,SectorLisp.X86.gc_cdr_regs]
      cases r <;> first | exact False.elim (notDi rfl) | exact False.elim (notSp rfl) | rfl
    exact (registers r notAx notCx notDi notSp).trans
      ((cdrPost.owned.post.registers r notAx notDi notSp notCx).trans
        (cdrRegister.trans ((carPost.owned.post.registers r notAx notDi notSp notCx).trans
          (prefixFrame.registers r notDi notSp))))
  have callerWord := gcEvent_memory_caller_word finalSegments outside pre.stackSegment pre.stackUpper
  have slot : afterCdr.bus.machine.arch.regs .sp+2 = before.bus.machine.arch.regs .sp := by
    rw [rawSp]; exact BitVec.sub_add_cancel _ _
  have callerNat : (afterCdr.bus.machine.arch.regs .sp).toNat+2 = (before.bus.machine.arch.regs .sp).toNat := by
    rw [rawNat]; omega
  have returned : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [slot] at ip
    exact ip.trans ((callers _ (by rw [callerNat]; exact Nat.le_refl _) pre.stackUpper).symm.trans callerWord)
  have post : FullImageGcRecursivePost image before.bus.machine.arch final.bus.machine.arch result.heap mark base
      nextCell result.next count result.root := {
    trace := fullImageGcArchitectureCore_steps_trans rawCore finishCore
    nextLower := by rw [resultEq]; change nextCell ≤ rq.next+1; have := carPost.owned.post.nextLower; have := cdrPost.owned.post.nextLower; omega
    staged := by rw [resultEq]; exact stage
    runtimeWrites := runtime, nativeCode := code, rootWord := by rw [resultEq]; exact rootWord
    sp := finalSp, returned := returned, registers := finalRegisters, segments := finalSegments
    direction := finalDirection, outsideBytes := outside }
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨world,inputs.trans rawInputs,queue,cursor,owner,running,noReset,previousReset,boundary,idle,acknowledge,
      unlocked,noNmi,noIntr,noTrap,noGrant,decision⟩
  exact ⟨final,count,_,⟨RunControl.steps_trans rawRun finishRun,
    ⟨post,data,stackBudget.entryFloor,heapRoom⟩,copy_collect copyRun,finalQuiet⟩,fullImageGc_bios_silent_trans rawBios finishBios,fuelOutside⟩

end SlispCompiler.Correctness
