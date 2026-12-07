import SectorLisp.X86.PrintAtomCallFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure PrintAtomControlFrame (before out : State) : Prop where
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : out.regs=before.regs
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

def printByteTest (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (printAtomSiteInstruction .byteTest) 2 before

def printByteDispatch (auxiliary : Bool) (before : State) : State :=
  execute (.branch .notEqual (signedByte 244)) 2 (printByteTest auxiliary before)

def printPointerTest (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (printAtomSiteInstruction .pointerTest) 2 before

def printPointerDispatch (auxiliary : Bool) (before : State) : State :=
  execute (.branch .sign (signedByte 204)) 2 (printPointerTest auxiliary before)

private theorem print_byte_control_frame (auxiliary : Bool) (before : State) :
    PrintAtomControlFrame before (printByteDispatch auxiliary before) := by
  unfold printByteDispatch
  by_cases branch : conditionHolds (printByteTest auxiliary before).flags .notEqual=true
  all_goals simp only [execute,branch,Bool.false_eq_true,ite_true,ite_false]
  all_goals constructor
  all_goals simp only [printByteTest,printAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,
    setIp,byteTestData,setFlags,byteLogicFlags]

private theorem print_pointer_control_frame (auxiliary : Bool) (before : State) :
    PrintAtomControlFrame before (printPointerDispatch auxiliary before) := by
  unfold printPointerDispatch
  by_cases branch : conditionHolds (printPointerTest auxiliary before).flags .sign=true
  all_goals simp only [execute,branch,Bool.false_eq_true,ite_true,ite_false]
  all_goals constructor
  all_goals simp only [printPointerTest,printAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,
    setIp,wordTestData,setFlags,wordLogicFlags]

/-- Actual TEST AL,AL defines ZF from the loaded byte for either AF choice. -/
theorem print_byte_test_zero (auxiliary : Bool) (before : State) :
    (printByteTest auxiliary before).flags.zero=true ↔ readByteReg before .al=0 := by
  change (((readByteReg before .al &&& readByteReg before .al) == 0)=true) ↔ _
  have same : readByteReg before .al &&& readByteReg before .al=readByteReg before .al := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]
  exact beq_iff_eq

private theorem print_byte_test_ip {before : State} (auxiliary : Bool) (entry : before.ip=175) :
    (printByteTest auxiliary before).ip=177 := by
  change before.ip+2=177
  rw [entry]
  rfl

/-- JNE177 goes to CALL167 for a nonzero byte and RET179 for the NUL. -/
theorem print_byte_dispatch_ip {before : State} (auxiliary : Bool) (entry : before.ip=175) :
    (printByteDispatch auxiliary before).ip=
      if readByteReg before .al=0 then 179 else 167 := by
  by_cases zeroByte : readByteReg before .al=0
  · have zero : (printByteTest auxiliary before).flags.zero=true :=
      (print_byte_test_zero auxiliary before).mpr zeroByte
    unfold printByteDispatch
    simp only [execute,conditionHolds,zero,Bool.not_true,Bool.false_eq_true,if_false,setIp,if_pos zeroByte]
    rw [print_byte_test_ip auxiliary entry]
    rfl
  · have zero : (printByteTest auxiliary before).flags.zero=false := by
      cases flag : (printByteTest auxiliary before).flags.zero with
      | false => rfl
      | true => exact False.elim (zeroByte ((print_byte_test_zero auxiliary before).mp flag))
    unfold printByteDispatch
    simp only [execute,conditionHolds,zero,Bool.not_false,if_true,setIp,if_neg zeroByte]
    rw [print_byte_test_ip auxiliary entry]
    rfl

/-- The TEST/JNE pair is built from its actual bytes without fixing AF. -/
theorem print_byte_dispatch_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=175) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecution 2 before (printByteDispatch auxiliary before) world world [] ∧
    RuntimeCodeLoaded (printByteDispatch auxiliary before) ∧
    PrintAtomControlFrame before (printByteDispatch auxiliary before) := by
  have testCode : RuntimeCodeLoaded (printByteTest auxiliary before) := code
  have first : RuntimeCore.Step before (printByteTest auxiliary before) :=
    ⟨auxiliary,print_atom_site_step code .byteTest entry auxiliary⟩
  have second : RuntimeCore.Step (printByteTest auxiliary before) (printByteDispatch auxiliary before) :=
    ⟨false,print_atom_site_step testCode .loopBranch (print_byte_test_ip auxiliary entry) false⟩
  have cpu : RuntimeCore.Steps 2 before (printByteDispatch auxiliary before) :=
    .succ first (.succ second (.zero _))
  have frame := print_byte_control_frame auxiliary before
  have outCode : RuntimeCodeLoaded (printByteDispatch auxiliary before) := by
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
  exact ⟨bios_execution_base_steps cpu world,outCode,frame⟩

/-- A bounded atom offset makes TEST SI,SI's sign flag false. -/
theorem print_pointer_dispatch_ip {before : State} (auxiliary : Bool) (entry : before.ip=170)
    (atomBound : (before.regs .si).toNat<32768) :
    (printPointerDispatch auxiliary before).ip=174 := by
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  have sign : (printPointerTest auxiliary before).flags.sign=false := by
    change decide (32768≤(before.regs .si &&& before.regs .si).toNat)=false
    rw [same]
    simp [show ¬32768≤(before.regs .si).toNat from by omega]
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  unfold printPointerDispatch
  simp only [execute,conditionHolds,sign,Bool.false_eq_true,if_false,setIp]
  rw [testIp]
  rfl

theorem print_pointer_dispatch_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=170) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecution 2 before (printPointerDispatch auxiliary before) world world [] ∧
    RuntimeCodeLoaded (printPointerDispatch auxiliary before) ∧
    PrintAtomControlFrame before (printPointerDispatch auxiliary before) := by
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  have testCode : RuntimeCodeLoaded (printPointerTest auxiliary before) := code
  have first : RuntimeCore.Step before (printPointerTest auxiliary before) :=
    ⟨auxiliary,print_atom_site_step code .pointerTest entry auxiliary⟩
  have second : RuntimeCore.Step (printPointerTest auxiliary before) (printPointerDispatch auxiliary before) :=
    ⟨false,print_atom_site_step testCode .listBranch testIp false⟩
  have cpu : RuntimeCore.Steps 2 before (printPointerDispatch auxiliary before) :=
    .succ first (.succ second (.zero _))
  have frame := print_pointer_control_frame auxiliary before
  have outCode : RuntimeCodeLoaded (printPointerDispatch auxiliary before) := by
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
  exact ⟨bios_execution_base_steps cpu world,outCode,frame⟩

def printAtomByte (auxiliary : Bool) (before : State) : State :=
  printByteDispatch auxiliary (printAtomLoad before)

structure PrintAtomBytePost (before out : State) : Prop where
  entry : out.ip=if before.memory (physical (before.segments .ds) (before.regs .si))=0 then 179 else 167
  code : RuntimeCodeLoaded out
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  accumulator : out.regs .ax=replaceLow (before.regs .ax)
    (before.memory (physical (before.segments .ds) (before.regs .si)))
  character : readByteReg out .al=before.memory (physical (before.segments .ds) (before.regs .si))
  source : out.regs .si=before.regs .si+1
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- LODSB174/TEST175/JNE177 are one real event-free three-step prefix.
The actual memory byte determines the output branch and AL, while AH and
all non-AX/SI registers retain their precise frame. -/
theorem print_atom_byte_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=174) (direction : before.flags.direction=false)
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 3 before (printAtomByte auxiliary before) ∧
    BiosExecution 3 before (printAtomByte auxiliary before) world world [] ∧
    PrintAtomBytePost before (printAtomByte auxiliary before) := by
  have loaded := print_atom_load_post code entry direction
  have loadRun : BiosExecution 1 before (printAtomLoad before) world world [] :=
    (print_atom_site_execution code .load entry false world).2
  have dispatch := print_byte_dispatch_execution loaded.code loaded.entry auxiliary world
  have run : BiosExecution 3 before (printAtomByte auxiliary before) world world [] := by
    simpa only [printAtomByte,List.nil_append] using bios_execution_append loadRun dispatch.1
  have frame := dispatch.2.2
  have target : (printAtomByte auxiliary before).ip=
      if before.memory (physical (before.segments .ds) (before.regs .si))=0 then 179 else 167 := by
    rw [printAtomByte,print_byte_dispatch_ip auxiliary loaded.entry,loaded.character]
  have character : readByteReg (printAtomByte auxiliary before) .al=
      before.memory (physical (before.segments .ds) (before.regs .si)) := by
    change BitVec.ofNat 8 (((printByteDispatch auxiliary (printAtomLoad before)).regs .ax).toNat/1)= _
    rw [frame.registers]
    exact loaded.character
  have post : PrintAtomBytePost before (printAtomByte auxiliary before) :=
    ⟨target,dispatch.2.1,frame.memory.trans loaded.memory,frame.segments.trans loaded.segments,
      (congrFun frame.registers .ax).trans loaded.accumulator,character,
      (congrFun frame.registers .si).trans loaded.source,
      (fun reg notAx notSi => (congrFun frame.registers reg).trans (loaded.registers reg notAx notSi)),
      frame.direction.trans (congrArg (fun f => f.direction) loaded.flags),
      frame.interrupt.trans (congrArg (fun f => f.interrupt) loaded.flags),
      frame.trap.trans (congrArg (fun f => f.trap) loaded.flags)⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_byte_test_zero
#print axioms SectorLisp.X86.print_byte_dispatch_ip
#print axioms SectorLisp.X86.print_byte_dispatch_execution
#print axioms SectorLisp.X86.print_pointer_dispatch_ip
#print axioms SectorLisp.X86.print_pointer_dispatch_execution
#print axioms SectorLisp.X86.print_atom_byte_execution
