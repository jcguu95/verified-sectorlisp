import SlispCompiler.Correctness.FullImageEchoPureResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Machine frames at the actual echo states, for repeatable queue execution.
Aided by Muse Spark and Codex. -/
theorem fullImage_echo_dispatch_machine_frame (machine : State) :
    (putCharDispatch machine).memory=machine.memory ∧
    (putCharDispatch machine).segments=machine.segments ∧
    (putCharDispatch machine).regs=machine.regs := by
  have compareMemory : (putCharCompare machine).memory=machine.memory := by
    change (byteAluData _ .cmp .al _).memory=machine.memory
    rw [byteAlu_memory]
    rfl
  have compareSegments : (putCharCompare machine).segments=machine.segments := by
    change (byteAluData _ .cmp .al _).segments=machine.segments
    rw [byteAlu_segments]
    rfl
  have compareRegs : (putCharCompare machine).regs=machine.regs := by
    change (byteAluData _ .cmp .al _).regs=machine.regs
    rw [byte_cmp_registers]
    rfl
  by_cases taken : conditionHolds (putCharCompare machine).flags .equal=true
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]


theorem fullImage_echo_dispatch_direction (before : State) :
    (putCharDispatch before).flags.direction = before.flags.direction := by
  by_cases taken : conditionHolds (putCharCompare before).flags .equal = true
  · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken]; rfl
  · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken]; rfl


/-- The pure tail exchanges AX/DX and pops the near return word while
preserving RAM and every other general register. -/
theorem fullImage_echo_return_machine_frame (before : State) :
    (putCharReturn before).memory = before.memory ∧
    (putCharReturn before).segments = before.segments ∧
    (putCharReturn before).regs .ax = before.regs .dx ∧
    (putCharReturn before).regs .dx = before.regs .ax ∧
    (putCharReturn before).regs .sp = before.regs .sp + 2 ∧
    (∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      (putCharReturn before).regs reg = before.regs reg) ∧
    (putCharReturn before).flags.direction = before.flags.direction := by
  have dispatch := fullImage_echo_dispatch_machine_frame before
  refine ⟨dispatch.1, dispatch.2.1, ?_, ?_, ?_, ?_,
    fullImage_echo_dispatch_direction before⟩
  · change (putCharDispatch before).regs .dx = _
    exact congrFun dispatch.2.2 .dx
  · change (putCharDispatch before).regs .ax = _
    exact congrFun dispatch.2.2 .ax
  · change (putCharDispatch before).regs .sp + 2 = _
    rw [dispatch.2.2]
  · intro reg notAx notDx notSp
    simp only [putCharReturn, putCharExchange, SectorLisp.X86.execute,
      setReg, setIp, ite_eq_right notAx, ite_eq_right notDx, ite_eq_right notSp]
    exact congrFun dispatch.2.2 reg

private theorem zero_body_eq {before out : State}
    (zero : ArchitectureCore.Steps 0 before out) : out = before := by
  cases zero
  rfl

/-- The real zero-body IRET endpoint restores all registers and flags;
the six actual interrupt writes remain in RAM. -/
theorem fullImage_echo_zero_machine_frame {before : State} {world : BiosWorld}
    (layout : InterruptLayout before) (witness : TeletypeFirmwareWitness before world)
    (count : witness.firmwareCount = 0) :
    FullImageScratchFrame before (iretData witness.exited) 6 ∧
    (∀ reg, (iretData witness.exited).regs reg = before.regs reg) ∧
    (iretData witness.exited).flags = before.flags := by
  have zero : ArchitectureCore.Steps 0 (interruptData before 16 2 witness.image) witness.exited := by
    rw [← count]
    exact witness.firmware
  rw [zero_body_eq zero]
  have control := interrupt_iret_return layout 16 2 witness.valid
  refine ⟨fullImage_interrupt_iret_scratch_frame layout 16 2 witness.valid, ?_, control.2.2.2.1⟩
  intro reg
  by_cases stack : reg = .sp
  · subst reg
    exact control.2.2.1
  · exact control.2.2.2.2.1 reg stack
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_echo_dispatch_machine_frame
#print axioms SlispCompiler.Correctness.fullImage_echo_dispatch_direction
#print axioms SlispCompiler.Correctness.fullImage_echo_return_machine_frame
#print axioms SlispCompiler.Correctness.fullImage_echo_zero_machine_frame
