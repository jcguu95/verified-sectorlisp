import SlispCompiler.Correctness.FullImageGcFreshChildEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Every word strictly above the two-byte store survives both actual RAM writes. -/
theorem fullImageDataStack_upper_word {st : State} {offset caller value : SectorLisp.X86.Word}
    (layout : FullImageDataStackWordLayout st offset)
    (above : offset.toNat+1 < caller.toNat)
    (below : caller.toNat+1 < 32768) :
    loadWord (storeWord st .ss offset value) .ss caller = loadWord st .ss caller := by
  have apart : WordApart (physical (st.segments .ss) caller)
      (physical (st.segments .ss) offset) := by
    apply wordApart_symm
    apply wordApart_of_lt (fullImageDataStack_word_bounds layout).2
    · rw [layout.ss,physical_boot_toNat]
      omega
    · rw [layout.ss,physical_boot_toNat,physical_boot_toNat]
      omega
  exact read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2

/-- The two actual fresh-prefix stores lie below every parent-owned word.
This includes the parent's original return slot, independently of its value. -/
theorem FullImageGcRecursiveFreshPre.child_caller_word
    {image : Image} {st : State} {h : Heap} {mark base next a : Nat} {car cdr : Ptr}
    (pre : FullImageGcRecursiveFreshPre image st h mark base next a car cdr)
    {caller : SectorLisp.X86.Word} (above : (st.regs .sp).toNat ≤ caller.toNat)
    (below : caller.toNat+1 < 32768) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After st))
    loadWord child .ss caller = loadWord st .ss caller := by
  dsimp only
  have floor := pre.stackFloor
  have upper := pre.stackUpper
  have sp2 := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := by
    refine ⟨pre.dataSegment,pre.stackSegment,?_,?_⟩
    · change 512 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2]; omega
    · change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
      rw [sp2]; omega
  have first := fullImageDataStack_upper_word layout
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    (caller := caller) (by change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < caller.toNat; rw [sp2]; omega) below
  have pushFrame : loadWord (gcFresh308After st) .ss caller = loadWord st .ss caller := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,loadWord] using first
  let moved := gcFresh310After (gcFresh308After st)
  have movedSp : moved.regs .sp = st.regs .sp-2 := by
    simp [moved,gcFresh310After,gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,setReg,setIp,storeWord,setMemory]
  have movedFloor : 512+2 ≤ (moved.regs .sp).toNat := by
    rw [movedSp]
    change 512+2 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
    rw [sp2]; omega
  have sp4 := word_decrement_toNat (moved.regs .sp) 2 (by omega)
  have movedAbove : (moved.regs .sp).toNat ≤ caller.toNat := by
    rw [movedSp]
    change (st.regs .sp-BitVec.ofNat 16 2).toNat ≤ caller.toNat
    rw [sp2]; omega
  have layoutMoved : FullImageDataStackWordLayout moved (moved.regs .sp-2) := by
    refine ⟨pre.dataSegment,pre.stackSegment,?_,?_⟩
    · change 512 ≤ (moved.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp4]; omega
    · change (moved.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
      rw [sp4]; omega
  have second := fullImageDataStack_upper_word layoutMoved (value := moved.ip+3)
    (caller := caller)
    (by change (moved.regs .sp-BitVec.ofNat 16 2).toNat+1 < caller.toNat; rw [sp4]; omega) below
  have callFrame : loadWord (gcFresh312After moved) .ss caller = loadWord moved .ss caller := by
    simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,loadWord] using second
  exact callFrame.trans pushFrame

/-- The SAME constructed three-step event witness retains every parent-owned stack word. -/
theorem FullImageGcRecursiveFreshPre.child_event_execution_with_caller_words
    {text : String} {image : Image} {before : InputControl.State SectorLisp.X86.Memory}
    {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {h : Heap} {mark base next a fuel : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image before.bus.machine.arch h mark base next a car cdr)
    (parentBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (fresh : before.bus.machine.prefetch.bytes = []) (cursor : before.bus.machine.prefetch.nextOffset = 308)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      (RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEntry image final.bus.machine.arch h mark base next car 315 ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .bx = 2 ∧ final.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      final.bus.machine.arch.flags.direction = false ∧
      FullImageGcRecursiveStackBudget fuel final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch = gcFresh312After (gcFresh310After (gcFresh308After before.bus.machine.arch))) ∧
      (∀ caller : SectorLisp.X86.Word, (before.bus.machine.arch.regs .sp).toNat ≤ caller.toNat →
        caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) := by
  obtain ⟨final,events,post⟩ := pre.child_event_execution profiles haltProfile waitProfile compiled
    parentBudget fresh cursor owner platform coherent running noReset previousReset boundary idle
    noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  rcases post with ⟨run,core,entry,data,bx,si,direction,budget,sp,saved,queue,cursorOut,world,inputs,ownerOut,runningOut,reset,boundaryOut,idleOut,ack,lock,nmi,trap,grant,decisionOut,arch⟩
  refine ⟨final,events,⟨run,core,entry,data,bx,si,direction,budget,sp,saved,queue,cursorOut,world,inputs,ownerOut,runningOut,reset,boundaryOut,idleOut,ack,lock,nmi,trap,grant,decisionOut,arch⟩,?_⟩
  intro caller above below
  rw [arch]
  exact pre.child_caller_word above below

end SlispCompiler.Correctness
