import SlispCompiler.Correctness.FullImageConsAllocationFourLiveSourceEvents
import SlispCompiler.Correctness.FullImageConsTailLiveSourceEvents
import SlispCompiler.Correctness.FullImageExecutionPre

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/- Actual ordinary native allocation4/runtime tail3 on live reader output.
No DataBytesLoaded, static frontier or DX environment role.
Aided by Muse Spark and Codex. -/
/-- Actual native allocation4/runtime tail3 has the canonical Cons RAM and
registers, reads its real return slot, and preserves all lower caller words. -/
theorem fullCompile_reader_cons_seven_live_source_events {text : String} {image : Image} {target : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (capacity : semantic.eval.data.next+1 < 8192)
    (found : lookupLabel image.labels 6 = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+24))
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.cons6 before.bus.machine.arch).memory ∧
      final.bus.machine.arch.regs = (SectorLisp.X86.cons6 before.bus.machine.arch).regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have ds : before.bus.machine.arch.segments .ds = 0x7c0 := by rw [pre.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : before.bus.machine.arch.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  obtain ⟨middle,firstEvents,firstRun,firstCore,memory1,regs1,runtime1,code1,quiet1,words1,entry1,queue1,cursor1⟩ :=
    fullCompile_cons_allocation_four_live_source_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.nativeCode
      pre.codeSegment found entry ds ss pre.bx pre.representation.runtime.evaluation.heap.frontier capacity quiet.queue
      (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle
      quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  obtain ⟨final,lastEvents,lastRun,lastCore,lastArch,cx2,ax2,di2,sp2,regs2,segments2,flags2,memory2,runtime2,code2,
    world2,inputs2,entry2,queue2,cursor2,words2,owner2,running2,reset2,phase2,idle2,ack2,lock2,nmi2,trap2,grant2,decision2⟩ :=
    fullCompile_cons_tail_live_source_events (before := middle) profiles haltProfile waitProfile compiled runtime1
      ((congrFun quiet1.segments .cs).trans pre.codeSegment) entry1 queue1 cursor1 quiet1.owner platform quiet1.world quiet1.running
      quiet1.noReset quiet1.reset quiet1.phase quiet1.idle quiet1.ack quiet1.decision quiet1.unlocked quiet1.grant quiet1.nmi quiet1.intr
      quiet1.trap code1
  have di1 : middle.bus.machine.arch.regs .di = before.bus.machine.arch.regs .cx := (congrFun regs1 .di).trans (by rfl)
  have ax : final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .cx := ax2.trans di1
  have cx : final.bus.machine.arch.regs .cx = before.bus.machine.arch.regs .cx+4 := cx2.trans (congrArg (fun w : Word => w+4) di1)
  have di : final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax := di2.trans quiet1.ax
  have sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 := sp2.trans (congrArg (fun w : Word => w+2) quiet1.sp)
  have registerFrame (r : SectorLisp.X86.Reg) (notAx : r ≠ .ax) (notCx : r ≠ .cx) (notDi : r ≠ .di) (notSp : r ≠ .sp) :
      final.bus.machine.arch.regs r = before.bus.machine.arch.regs r := by
    rw [regs2 r notAx notCx notDi notSp,regs1]
    cases r <;> first | exact False.elim (notAx rfl) | exact False.elim (notCx rfl) | exact False.elim (notDi rfl) | exact False.elim (notSp rfl) | rfl
  have registers : final.bus.machine.arch.regs = (SectorLisp.X86.cons6 before.bus.machine.arch).regs := by
    funext r;rw [SectorLisp.X86.cons6_regs]
    cases r
    · exact ax
    · exact cx
    · exact registerFrame .dx (by decide) (by decide) (by decide) (by decide)
    · exact registerFrame .bx (by decide) (by decide) (by decide) (by decide)
    · exact sp
    · exact registerFrame .bp (by decide) (by decide) (by decide) (by decide)
    · exact registerFrame .si (by decide) (by decide) (by decide) (by decide)
    · exact di
  have returnWord : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [entry2,quiet1.sp]
    exact words1 _ pre.room.upper
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := world2,inputs := inputs2.trans quiet1.inputs,queue := queue2,cursor := cursor2,owner := owner2,running := running2,
    noReset := by rw [inputs2];exact quiet1.noReset,previousReset := reset2,boundary := phase2,idle := idle2,acknowledge := ack2,
    unlocked := lock2,noNmi := nmi2,noIntr := by rw [inputs2];exact quiet1.intr,noTrap := trap2,noGrant := grant2,decision := decision2 }
  exact ⟨final,_,RunControl.steps_trans firstRun lastRun,fullImageGcArchitectureCore_steps_trans firstCore lastCore,
    memory2.trans memory1,registers,segments2.trans quiet1.segments,flags2.trans quiet1.flags,returnWord,runtime2,code2,
    fun offset bounded => (words2 offset).trans (words1 offset bounded),resumed⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_seven_live_source_events
