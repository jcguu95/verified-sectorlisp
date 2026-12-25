import SlispCompiler.Correctness.FullImageApplyBuiltinSelectionBiosEvents

/- Actual source CMP42 ZF, all four pairs and real Apply334 binary selection.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_binary_compare_zero {symbol : Nat} {st : ArchitecturalState}
    (word : st.regs .ax=SectorLisp.X86.encodePtr (.atom symbol)) (bound : symbol≤50) :
    (FullImageBuiltinCompareSite.cdr.arch st).flags.zero=decide (symbol=42) := by
  have retained : (FullImageBuiltinCompareSite.cdr.arch st).flags=(FullImageBuiltinCompareSite.cdr.cmpArch st).flags := by
    unfold FullImageBuiltinCompareSite.arch
    rw [←fullImage_short_branch_arch]
    unfold fullImageShortBranchArch ControlFlow.conditionalData
    split <;> rfl
  rw [retained]
  change (SectorLisp.X86.RuntimeCore.execute false (fullImageCmpAlInstruction 42) 2 st).flags.zero=_
  rw [←fullImage_cmp_al_arch]
  change (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg st .al) 42 st.flags false).zero=_
  have al := fullImage_builtin_symbol_al word bound
  have equal : (SectorLisp.X86.readByteReg st .al==(42 : Byte))=decide (symbol=42) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro same
      rw [←al,same];rfl
    · intro same
      apply BitVec.eq_of_toNat_eq
      exact al.trans same
  exact (congrArg (fun flags : Flags => flags.zero)
    (fullImage_cmp_byte_flags (SectorLisp.X86.readByteReg st .al) (42 : Byte) st.flags)).trans
    ((fullImage_cmp_byte_zero_bool (SectorLisp.X86.readByteReg st .al) (42 : Byte) st.flags).trans equal)

variable {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
  {localEnvironment : Ptr} {world : SectorLisp.X86.BiosWorld} {environment : InterruptLifecycle.Environment Memory}
  {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}

theorem fullCompile_binary_symbol_selection_trace {text : String} {symbol : Nat} {before : InputControl.State Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (lower : 42≤symbol) (upper : symbol<50)
    (entry : before.bus.machine.arch.ip=260)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events, FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile before final 8 events ∧
      final.bus.machine.arch.ip=276 ∧ final.bus.machine.arch.flags.zero=decide (symbol=42) := by
  have bound : symbol≤50 := by omega
  have print : symbol≠28 := by omega
  have read : symbol≠23 := by omega
  have car : symbol≠34 := by omega
  obtain ⟨first,events1,trace1,ip1⟩ := fullCompile_builtin_symbol_pair_trace (world:=world) (profiles:=profiles) (haltProfile:=haltProfile) (waitProfile:=waitProfile) .print compiled pre data word bound entry platform quiet
  have entry1 : first.bus.machine.arch.ip=264 := by
    simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
      FullImageBuiltinCompareSite.site,print] using ip1
  have word1 := (congrFun trace1.frame.registers .ax).trans word
  obtain ⟨second,events2,trace2,ip2⟩ := fullCompile_builtin_symbol_pair_trace (world:=world) (profiles:=profiles) (haltProfile:=haltProfile) (waitProfile:=waitProfile) .read compiled trace1.common trace1.data word1 bound entry1
    platform {trace1.quiet with inputs:=rfl}
  have trace12 := trace1.trans trace2
  have entry2 : second.bus.machine.arch.ip=268 := by
    simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
      FullImageBuiltinCompareSite.site,read] using ip2
  have word2 := (congrFun trace12.frame.registers .ax).trans word
  obtain ⟨third,events3,trace3,ip3⟩ := fullCompile_builtin_symbol_pair_trace (world:=world) (profiles:=profiles) (haltProfile:=haltProfile) (waitProfile:=waitProfile) .car compiled trace12.common trace12.data word2 bound entry2
    platform {trace12.quiet with inputs:=rfl}
  have trace123 := trace12.trans trace3
  have entry3 : third.bus.machine.arch.ip=272 := by
    simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
      FullImageBuiltinCompareSite.site,car] using ip3
  have word3 := (congrFun trace123.frame.registers .ax).trans word
  obtain ⟨final,events4,run4,cpu4,core4,bios4,arch4,ip4,common4,data4,words4,quiet4⟩ :=
    fullCompile_builtin_compare_source_bios_events .cdr world profiles haltProfile waitProfile compiled trace123.common trace123.data
      entry3 platform {trace123.quiet with inputs:=rfl}
  rw [fullImage_builtin_symbol_test .cdr word3 bound] at ip4
  have frame4 : SectorLisp.X86.PairlisControlFrame third.bus.machine.arch final.bus.machine.arch := by
    rw [arch4];exact fullImage_builtin_compare_arch_frame .cdr _
  have trace4 : FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile third final 2 events4 :=
    ⟨run4,cpu4,core4,bios4,common4,data4,frame4,words4,quiet4⟩
  refine ⟨final,_,trace123.trans trace4,?_,?_⟩
  · simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
      FullImageBuiltinCompareSite.site,show ¬symbol<42 by omega] using ip4
  · rw [arch4];exact fullImage_binary_compare_zero word3 bound

theorem fullCompile_apply_binary_selection_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (lower : 42≤symbol) (upper : symbol<50)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=276 ∧
      final.bus.machine.arch.flags.zero=decide (symbol=42) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have bounded : symbol≤50 := by omega
  have notAtom : symbol≠50 := by omega
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,arch1,ip1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_low_builtin_header_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      functionWord bounded argumentWord entry platform quiet
  have entry1 : middle.bus.machine.arch.ip=260 := by simpa [notAtom] using ip1
  have word1 := (frame1.registers .ax (by decide)).trans functionWord
  obtain ⟨final,events2,trace2,ip2,zero2⟩ := fullCompile_binary_symbol_selection_trace (world:=world) (profiles:=profiles)
    (haltProfile:=haltProfile) (waitProfile:=waitProfile) compiled common1 data1 word1 lower upper entry1 platform {quiet1 with inputs:=rfl}
  have cpu := fullImageConsCpu_steps_trans cpu1 trace2.cpu
  have frame : SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch :=
    ⟨trace2.frame.memory.trans frame1.memory,trace2.frame.segments.trans frame1.segments,
      fun reg apart => (congrFun trace2.frame.registers reg).trans (frame1.registers reg apart),
      trace2.frame.direction.trans frame1.direction,trace2.frame.interrupt.trans frame1.interrupt,
      trace2.frame.trap.trans frame1.trap⟩
  exact ⟨final,_,RunControl.steps_trans run1 trace2.run,cpu,fullImageGcArchitectureCore_steps_trans core1 trace2.core,
    SectorLisp.X86.bios_execution_base_steps cpu world,ip2,zero2,(congrFun trace2.frame.registers .di).trans firstWord,
    firstBound,frame,trace2.common,trace2.data,fun offset => (trace2.words offset).trans (words1 offset),
    {trace2.quiet with inputs:=trace2.quiet.inputs.trans quiet1.inputs}⟩
end SlispCompiler.Correctness
