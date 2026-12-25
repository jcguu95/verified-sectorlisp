/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcCarCdrBiosEventTransport
import SlispCompiler.Correctness.FullImageGcFuelCarTightBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Both exact predecessor-fuel implementations construct actual child returns.
The source subruns, actual CALL-installed315/320 and all owned resources
refer to the same event endpoints. No successful child history is an input. -/
theorem fullImageGc_fresh_children_tight_fuel_owned_bios_event_from_ih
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
    ∃ rp rq carBefore afterCar cdrBefore afterCdr carSteps cdrSteps prefixEvents carEvents cdrPrefixEvents cdrEvents,
      copy src mark fuel h nextCell car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      result = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        (((prefixEvents ++ carEvents) ++ cdrPrefixEvents) ++ cdrEvents) (.ordinary afterCdr) ∧
      SectorLisp.X86.ArchitectureCore.Steps (11+carSteps+3+cdrSteps) before.bus.machine.arch afterCdr.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (11+carSteps+3+cdrSteps) before.bus.machine.arch afterCdr.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        carBefore afterCar src h rp.heap mark base nextCell rp.next carSteps car rp.root carEvents ∧
      FullImageGcCdrRawTransport image afterCar.bus.machine.arch cdrBefore.bus.machine.arch src rp.heap
        mark base rp.next rp.root cdr ∧
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        cdrBefore afterCdr src rp.heap rq.heap mark base rp.next rq.next cdrSteps cdr rq.root cdrEvents ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch carBefore.bus.machine.arch ∧
      cdrBefore.bus.machine.arch = SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch ∧
      afterCdr.inputs = before.inputs ∧ afterCdr.bus.machine.arch.ip = 320 ∧
      afterCdr.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
      (∀ p : Address, SectorLisp.X86.GcOutside carBefore.bus.machine.arch nextCell rp.next fuel p →
        afterCar.bus.machine.arch.memory p = carBefore.bus.machine.arch.memory p) ∧
      (∀ p : Address, SectorLisp.X86.GcOutside cdrBefore.bus.machine.arch rp.next rq.next fuel p →
        afterCdr.bus.machine.arch.memory p = cdrBefore.bus.machine.arch.memory p) := by
  obtain ⟨rp,rq,carBefore,afterCar,carSteps,prefixEvents,carEvents,carRun,cdrRun,freshCell,nextFresh,resultEq,
    carRunEvents,carCore,carBios,carEntry,savedCdr,frame,carPost,carInputs,carFuelFrame⟩ :=
      fullImageGc_fresh_car_tight_fuel_owned_bios_event_from_ih biosWorld profiles haltProfile waitProfile compiled notOld source copyRun
        sourceChildren closed agree pre bx si direction stackBudget heapRoom staticBound platform quiet ih
  obtain ⟨handoff,cdrBudget,cdrUpper,carSp⟩ := carPost.carCdrResources carRun pre carEntry frame sourceChildren
    closed agree (sourceChildren a car cdr source).2 savedCdr bx si direction stackBudget
  obtain ⟨cdrBefore,cdrPrefixEvents,cdrRunEvents,cdrCore,cdrPrefixBios,transport,childBudget,childQuiet,childArch,childInputs⟩ :=
    carPost.cdr_bios_event_entry biosWorld profiles haltProfile waitProfile compiled handoff cdrBudget cdrUpper platform
  have cdrRoom : rq.next+1 < 8192 := by
    have resultNext : result.next = rq.next+1 := by rw [resultEq]
    omega
  obtain ⟨afterCdr,cdrSteps,cdrEvents,cdrPost,cdrBios,cdrFuelFrame⟩ := ih transport.sourceChildren transport.closed cdrRun transport.agree
    transport.entry transport.bx transport.si transport.direction childBudget cdrRoom staticBound platform childQuiet
  have finalInputs : afterCdr.inputs = before.inputs := cdrPost.quiet.inputs.trans (childInputs.trans carInputs)
  have finalIp : afterCdr.bus.machine.arch.ip = 320 := cdrPost.owned.post.returned.trans transport.entry.returnAddress
  have finalSp : afterCdr.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 := by
    rw [cdrPost.owned.post.sp,childArch,SectorLisp.X86.gc_cdr_regs]
    exact (BitVec.sub_add_cancel _ _).trans carSp
  exact ⟨rp,rq,carBefore,afterCar,cdrBefore,afterCdr,carSteps,cdrSteps,prefixEvents,carEvents,cdrPrefixEvents,cdrEvents,
    carRun,cdrRun,freshCell,nextFresh,resultEq,
    RunControl.steps_trans (RunControl.steps_trans carRunEvents cdrRunEvents) cdrPost.execution,
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans carCore cdrCore) cdrPost.owned.post.trace,
    fullImageGc_bios_silent_trans (fullImageGc_bios_silent_trans carBios cdrPrefixBios) cdrBios,
    carPost,transport,cdrPost,frame,childArch,finalInputs,finalIp,finalSp,carFuelFrame,cdrFuelFrame⟩

end SlispCompiler.Correctness
