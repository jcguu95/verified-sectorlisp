import SlispCompiler.Correctness.FullImageConsAllocationQuiet
import SlispCompiler.Correctness.FullImageConsAllocationStackFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem FullImageConsAllocationQuiet.trans {before middle final : InputControl.State Memory}
    (first : FullImageConsAllocationQuiet before middle) (second : FullImageConsAllocationQuiet middle final) :
    FullImageConsAllocationQuiet before final := by
  exact {
    segments := second.segments.trans first.segments,flags := second.flags.trans first.flags
    ax := second.ax.trans first.ax,bx := second.bx.trans first.bx,sp := second.sp.trans first.sp
    world := second.world,inputs := second.inputs.trans first.inputs,owner := second.owner,running := second.running
    noReset := second.noReset,reset := second.reset,phase := second.phase,idle := second.idle,ack := second.ack
    unlocked := second.unlocked,nmi := second.nmi,intr := second.intr,trap := second.trap,grant := second.grant,decision := second.decision }

/-- The SAME three-step witness performs both actual heap stores. Its CX is
still the saved car; frontier restoration belongs to runtime246 LEA. -/
theorem fullCompile_cons_allocation_three_event_execution {text : String} {image : Image} {target nextCell : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+24))
    (ds : before.bus.machine.arch.segments .ds = 0x7c0) (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (bx : before.bus.machine.arch.regs .bx = 2) (cx : before.bus.machine.arch.regs .cx = SectorLisp.X86.encodeCell nextCell)
    (room : nextCell+1 < 8192) (staticBound : image.initialHeap.size ≤ nextCell)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+24))
    (owner : before.bus.machine.busOwner = .cpu) (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory) (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.cons3 before.bus.machine.arch ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageConsAllocationQuiet before final ∧
      (∀ caller : Word, caller.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+30) ∧
      final.bus.machine.prefetch.bytes = (if decide (target%2 = 1) then [0xe9] else []) ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+30+(if decide (target%2 = 1) then 1 else 0)) := by
  let queued := decide (target%2 = 1)
  let one := fullImageConsAllocationPairReturned .xchg false target profiles before
  let two := fullImageConsAllocationPairReturned .first queued target profiles one
  let final := fullImageConsAllocationPairReturned .second queued target profiles two
  have step1 := fullCompile_cons_allocation_pair_event_step .xchg false profiles haltProfile waitProfile compiled code cs found fresh
    (by simpa [FullImageConsAllocationPairKind.offset,BitVec.add_zero] using next) owner (by intro impossible;cases impossible) platform coherent running noReset previousReset boundary idle ack decision noGrant
  have core1 := fullCompile_cons_allocation_pair_returned_core .xchg false profiles before compiled code cs found entry
  have quiet1 := fullImageCons_allocation_pair_quiet .xchg false target profiles before owner noReset previousReset boundary idle ack unlocked noGrant noNmi noIntr noTrap
  obtain ⟨_,_,_,memory1,ip1,_,_⟩ := fullImageCons_allocation_pair_returned_frame .xchg false target profiles before
  have code1 : CodeBytesLoaded image one.bus.machine.arch := by intro offset byte member;rw [memory1];exact code offset byte member
  have cs1 : one.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := (congrFun quiet1.segments .cs).trans cs
  have ds1 : one.bus.machine.arch.segments .ds = 0x7c0 := (congrFun quiet1.segments .ds).trans ds
  obtain ⟨queue1,cursor1⟩ := fullCompile_cons_allocation_pair_returned_queue .xchg false profiles before compiled code cs found (by intro impossible;cases impossible)
  have queue1' : one.bus.machine.prefetch.bytes = if queued then [0x89] else [] := by
    by_cases even : target%2 = 0
    · simpa [queued,fullImageConsAllocationNextOpcode,even,show ¬target%2=1 by omega] using queue1
    · simpa [queued,fullImageConsAllocationNextOpcode,even,show target%2=1 by omega] using queue1
  have cursor1' : one.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+26)+(if queued then 1 else 0) := by
    by_cases even : target%2 = 0
    · simpa [queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show ¬target%2=1 by omega] using cursor1
    · simpa [queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show target%2=1 by omega,BitVec.ofNat_add_ofNat] using cursor1
  have ip1' : one.bus.machine.arch.ip = BitVec.ofNat 16 (target+26) := ip1.trans (by rw [entry];exact BitVec.ofNat_add_ofNat _ _)
  have odd1 : queued = true → (target+26)%2 = 1 := by intro q;have p := of_decide_eq_true q;omega
  have step2 := fullCompile_cons_allocation_pair_event_step .first queued profiles haltProfile waitProfile compiled code1 cs1 found queue1' cursor1'
    quiet1.owner odd1 platform quiet1.world quiet1.running quiet1.noReset quiet1.reset quiet1.phase quiet1.idle quiet1.ack quiet1.decision quiet1.grant
  have core2 := fullCompile_cons_allocation_pair_returned_core .first queued profiles one compiled code1 cs1 found ip1'
  have quiet2 := fullImageCons_allocation_pair_quiet .first queued target profiles one quiet1.owner quiet1.noReset quiet1.reset quiet1.phase quiet1.idle quiet1.ack quiet1.unlocked quiet1.grant quiet1.nmi quiet1.intr quiet1.trap
  have memory2 : two.bus.machine.arch.memory = SectorLisp.X86.write16 one.bus.machine.arch.memory
      (SectorLisp.X86.physical (one.bus.machine.arch.segments .ds) (one.bus.machine.arch.regs .di)) (one.bus.machine.arch.regs .cx) := by
    rw [fullImageCons_allocation_pair_returned_arch];exact nativeCons_allocationFirstStore_memory _
  have code2 : CodeBytesLoaded image two.bus.machine.arch := code1.fullImage_data_word_frame (fullCompile_loaderCertificate compiled).addresses ds1 memory2
  have cs2 : two.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := (congrFun quiet2.segments .cs).trans cs1
  obtain ⟨queue2,cursor2⟩ := fullCompile_cons_allocation_pair_returned_queue .first queued profiles one compiled code1 cs1 found odd1
  have queue2' : two.bus.machine.prefetch.bytes = if queued then [0x89] else [] := by
    by_cases even : target%2 = 0
    · simpa [two,queued,fullImageConsAllocationNextOpcode,even,show ¬target%2=1 by omega] using queue2
    · simpa [two,queued,fullImageConsAllocationNextOpcode,even,show target%2=1 by omega] using queue2
  have cursor2' : two.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+28)+(if queued then 1 else 0) := by
    by_cases even : target%2 = 0
    · simpa [two,queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show ¬target%2=1 by omega] using cursor2
    · simpa [two,queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show target%2=1 by omega,BitVec.ofNat_add_ofNat] using cursor2
  have ip2 := (fullImageCons_allocation_pair_returned_frame .first queued target profiles one).2.2.2.2.1
  have ip2' : two.bus.machine.arch.ip = BitVec.ofNat 16 (target+28) := ip2.trans (by rw [ip1'];exact BitVec.ofNat_add_ofNat _ _)
  have odd2 : queued = true → (target+28)%2 = 1 := by intro q;have p := of_decide_eq_true q;omega
  have step3 := fullCompile_cons_allocation_pair_event_step .second queued profiles haltProfile waitProfile compiled code2 cs2 found queue2' cursor2'
    quiet2.owner odd2 platform quiet2.world quiet2.running quiet2.noReset quiet2.reset quiet2.phase quiet2.idle quiet2.ack quiet2.decision quiet2.grant
  have core3 := fullCompile_cons_allocation_pair_returned_core .second queued profiles two compiled code2 cs2 found ip2'
  have quiet3 := fullImageCons_allocation_pair_quiet .second queued target profiles two quiet2.owner quiet2.noReset quiet2.reset quiet2.phase quiet2.idle quiet2.ack quiet2.unlocked quiet2.grant quiet2.nmi quiet2.intr quiet2.trap
  have actual : final.bus.machine.arch = SectorLisp.X86.cons3 before.bus.machine.arch := by
    rw [fullImageCons_allocation_pair_returned_arch,fullImageCons_allocation_pair_returned_arch,fullImageCons_allocation_pair_returned_arch]
    rw [fullImageCons_allocation_pair_arch .xchg];rfl
  obtain ⟨finalRuntime,finalCode,finalData⟩ := fullImageCons_byteViews compiled ds bx cx room staticBound runtime code data
  have finalMemory : final.bus.machine.arch.memory = (SectorLisp.X86.cons6 before.bus.machine.arch).memory := by rw [actual];rfl
  have runtimeFinal : RuntimePatchesLoaded image final.bus.machine.arch := by intro offset byte member;rw [finalMemory];exact finalRuntime offset byte member
  have codeFinal : CodeBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [finalMemory];exact finalCode offset byte member
  have dataFinal : DataBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [finalMemory];exact finalData offset byte member
  have callers : ∀ caller : Word, caller.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    intro caller below;rw [actual];exact fullImageCons_allocation_stack_word ds ss bx cx room caller below
  have ip3 := (fullImageCons_allocation_pair_returned_frame .second queued target profiles two).2.2.2.2.1
  have finalIp : final.bus.machine.arch.ip = BitVec.ofNat 16 (target+30) := ip3.trans (by rw [ip2'];exact BitVec.ofNat_add_ofNat _ _)
  obtain ⟨queue3,cursor3⟩ := fullCompile_cons_allocation_pair_returned_queue .second queued profiles two compiled code2 cs2 found odd2
  have queue3' : final.bus.machine.prefetch.bytes = if queued then [0xe9] else [] := by
    by_cases even : target%2 = 0
    · simpa [final,queued,fullImageConsAllocationNextOpcode,even,show ¬target%2=1 by omega] using queue3
    · simpa [final,queued,fullImageConsAllocationNextOpcode,even,show target%2=1 by omega] using queue3
  have cursor3' : final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+30+(if queued then 1 else 0)) := by
    by_cases even : target%2 = 0
    · simpa [final,queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show ¬target%2=1 by omega] using cursor3
    · simpa [final,queued,FullImageConsAllocationPairKind.offset,Nat.add_assoc,even,show target%2=1 by omega] using cursor3
  exact ⟨final,_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),actual,runtimeFinal,codeFinal,dataFinal,
    (quiet1.trans quiet2).trans quiet3,callers,finalIp,queue3',cursor3'⟩

end SlispCompiler.Correctness
