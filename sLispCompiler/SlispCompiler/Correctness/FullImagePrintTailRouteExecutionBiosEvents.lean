import SlispCompiler.Correctness.FullImagePrintTailBranchExecutionBiosEvents

/- The complete actual tail-type route: negative cells to124, NIL to145,
positive dotted tails to140. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePrintTailTarget (tail : Word) : Nat :=
  if decide (32768≤tail.toNat) then 124 else if tail==0 then 145 else 140

theorem fullCompile_print_tail_route_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=136)
    (sign : before.bus.machine.arch.flags.sign=decide (32768≤(before.bus.machine.arch.regs .si).toNat))
    (zero : before.bus.machine.arch.flags.zero=(before.bus.machine.arch.regs .si==0))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (fullImagePrintTailTarget (before.bus.machine.arch.regs .si)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨branched,event1,run1,cpu1,core1,bios1,arch1,ip1,regs1,memory1,segments1,flags1,pre1,data1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_print_tail_branch_execution_bios_events world profiles haltProfile waitProfile compiled pre data
      (Or.inl ⟨rfl,rfl,rfl,rfl⟩) entry platform quiet
  by_cases taken : before.bus.machine.arch.flags.sign=true
  · have choice : FullImageShortBranchKind.sign.taken before.bus.machine.arch=true := taken
    have ip : branched.bus.machine.arch.ip=124 := by simp only [choice,ite_true] at ip1;exact ip1.trans rfl
    have sourceSign : decide (32768≤(before.bus.machine.arch.regs .si).toNat)=true := sign.symm.trans taken
    have target : fullImagePrintTailTarget (before.bus.machine.arch.regs .si)=124 := by simp only [fullImagePrintTailTarget,sourceSign,ite_true]
    exact ⟨1,branched,_,.next run1 (.refl _),.succ core1 (.zero _),bios1,by rw [target];exact ip,
      regs1,memory1,segments1,flags1,pre1,data1,words1,ready1.fresh queue1 cursor1⟩
  · have no : before.bus.machine.arch.flags.sign=false := Bool.eq_false_iff.mpr taken
    have choice : FullImageShortBranchKind.sign.taken before.bus.machine.arch=false := no
    have ip : branched.bus.machine.arch.ip=138 := by simp only [choice,Bool.false_eq_true,ite_false] at ip1;exact ip1.trans rfl
    obtain ⟨final,event2,run2,cpu2,core2,bios2,arch2,ip2,regs2,memory2,segments2,flags2,pre2,data2,words2,ready2,queue2,cursor2⟩ :=
      fullCompile_print_tail_branch_execution_bios_events world profiles haltProfile waitProfile compiled pre1 data1
        (Or.inr ⟨rfl,rfl,rfl,rfl⟩) ip platform {(ready1.fresh queue1 cursor1) with inputs:=rfl}
    have sourceSign : decide (32768≤(before.bus.machine.arch.regs .si).toNat)=false := sign.symm.trans no
    have sourceZero : FullImageShortBranchKind.equal.taken branched.bus.machine.arch=(before.bus.machine.arch.regs .si==0) := by
      change branched.bus.machine.arch.flags.zero=_;rw [flags1,zero]
    have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (fullImagePrintTailTarget (before.bus.machine.arch.regs .si)) := by
      rw [ip2,sourceZero];simp only [fullImagePrintTailTarget,sourceSign,Bool.false_eq_true,ite_false]
    have bios := SectorLisp.X86.bios_execution_append bios1 bios2
    exact ⟨2,final,_,RunControl.steps_trans (.next run1 (.refl _)) (.next run2 (.refl _)),
      .succ core1 (.succ core2 (.zero _)),by simpa only [List.append_nil] using bios,
      finalIp,regs2.trans regs1,memory2.trans memory1,segments2.trans segments1,flags2.trans flags1,pre2,data2,
      fun offset => (words2 offset).trans (words1 offset),(ready1.trans ready2).fresh queue2 cursor2⟩
end SlispCompiler.Correctness
