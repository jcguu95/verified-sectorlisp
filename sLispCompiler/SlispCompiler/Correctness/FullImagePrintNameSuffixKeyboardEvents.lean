import SlispCompiler.Correctness.FullImagePrintNameSuffixBiosEvents
import SlispCompiler.Correctness.FullImagePrintAtomTerminatorReturnBoundaryBiosEvents
import SlispCompiler.Correctness.FullImagePrintCharacterReentryKeyboardEvents

/- Uniform actual runtimeNames induction, including CR/LF and genuine NUL RET.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def FullImagePrintNameSuffixKeyboardExecution (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before : InputControl.State Memory) (world : SectorLisp.X86.BiosWorld)
    (offset index : Nat) (name : List Byte) (limit reserve : Nat) (keyboardCursor : SectorLisp.X86.Word)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∃ count final events,
    RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
    SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
    SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop index)}
      ((AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop index)).map SectorLisp.X86.BiosEvent.teletype) ∧
    final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
    final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
    final.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+name.length+1) ∧
    SectorLisp.X86.printRegistersOf final.bus.machine.arch=
      AssemblyPrinter.nameRegisters (name.drop index) (SectorLisp.X86.printRegistersOf before.bus.machine.arch) ∧
    (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
    DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
    (∀ wordOffset : Word,(before.bus.machine.arch.regs .sp).toNat≤wordOffset.toNat → wordOffset.toNat+1<32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
    FullImageGcRecursiveEventQuiet before final ∧
    FullImageKeyboardEnvironment final.bus.machine.arch
      {world with teletype:=world.teletype++AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop index)} keyboardCursor

theorem fullCompile_print_name_suffix_keyboard_induction
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {offset limit reserve : Nat} {name : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (found : AssemblyConcrete.runtimeNames semantic offset=some name)
    (nativeReserve : 15904≤reserve) (platform : environment.platform=OperandBus.ramPlatform) :
    ∀ remaining index (world : SectorLisp.X86.BiosWorld) (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
      index+remaining=name.length →
      FullImageExecutionPre image semantic before.bus.machine.arch limit reserve →
      DataBytesLoaded image before.bus.machine.arch → FullImageTeletypeStubLoaded before.bus.machine.arch →
      FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor →
      before.bus.machine.arch.ip=174 → before.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+index) →
      FullImageGcRecursiveEventQuiet before before →
      FullImagePrintNameSuffixKeyboardExecution image semantic before world offset index name limit reserve keyboardCursor environment profiles haltProfile waitProfile := by
  intro remaining
  induction remaining with
  | zero =>
    intro index world before keyboardCursor span pre data stub keyboard entry si quiet
    have same : index=name.length := by omega
    subst index
    obtain ⟨final,events,run,cpu,core,bios,ip,al,siFinal,sp,regs,memory,segments,common,loaded,words,quietFinal,ax⟩ :=
      fullCompile_print_atom_terminator_return_boundary_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry found si platform quiet
    have observed : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop name.length)}
        ((AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop name.length)).map SectorLisp.X86.BiosEvent.teletype) := by
      simpa only [List.drop_length,AssemblyPrinter.nameRequests,List.flatMap_nil,List.map_nil,List.append_nil] using bios
    have pair : SectorLisp.X86.printRegistersOf final.bus.machine.arch=
        AssemblyPrinter.nameRegisters (name.drop name.length) (SectorLisp.X86.printRegistersOf before.bus.machine.arch) := by
      simp only [List.drop_length,AssemblyPrinter.nameRegisters,SectorLisp.X86.printRegistersOf]
      rw [ax,regs .dx (by decide) (by decide) (by decide)]
    exact ⟨4,final,events,run,core,observed,ip,sp,siFinal,pair,fun reg ax dx si sp => regs reg ax si sp,
      segments,common,loaded,stub.memory_frame memory,fun wordOffset _ _ => words wordOffset,quietFinal,
      ⟨(keyboard.memory_frame memory).queue,(keyboard.memory_frame memory).code,
       (keyboard.memory_frame memory).vector,(keyboard.memory_frame memory).stub⟩⟩
  | succ remaining ih =>
    intro index world before keyboardCursor span pre data stub keyboard entry si quiet
    have inside : index<name.length := by omega
    have different : index≠name.length := by omega
    obtain ⟨loadedState,events1,run1,cpu1,core1,bios1,ip1,al1,si1,zero1,regs1,memory1,segments1,pre1,data1,words1,ready1,queue1,cursor1,ax1⟩ :=
      fullCompile_print_atom_name_registers_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry found (by omega) si platform quiet
    simp only [ite_eq_right different,dite_eq_left inside] at ip1 al1 queue1 cursor1 ax1
    have quiet1 : FullImageGcRecursiveEventQuiet loadedState loadedState :=
      {ready1.fresh queue1 (cursor1.trans ip1.symm) with inputs:=rfl}
    have symbol := (SectorLisp.X86.symbol_scan_to_table pre.representation.runtime.symbols offset name found).2
    have siBound : (loadedState.bus.machine.arch.regs .si).toNat<32768 := by
      rw [si1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show offset+index+1<65536 by have := symbol.bound;omega)]
      have := symbol.bound;omega
    have restore : reserve-2+2=reserve := Nat.sub_add_cancel (by omega)
    have callPre : FullImageExecutionPre image semantic loadedState.bus.machine.arch limit (reserve-2+2) := by rw [restore];exact pre1
    obtain ⟨reentered,events2,run2,core2,bios2,ip2,sp2,pair2,regs2,segments2,pre2,data2,stub2,words2,quiet2,keyboard2⟩ :=
      fullCompile_print_character_reentry_keyboard_events (reserve:=reserve-2) world auxiliary testAuxiliary profiles haltProfile waitProfile
        compiled callPre data1 (stub.memory_frame memory1) (keyboard.memory_frame memory1) ip1 (by rw [restore];exact nativeReserve) siBound platform quiet1
    rw [restore] at pre2
    have context1 : fullImagePrintContext loadedState.bus.machine.arch=fullImagePrintContext before.bus.machine.arch :=
      (fullImage_print_context_execution pre1).trans (fullImage_print_context_execution pre).symm
    have context2 : fullImagePrintContext reentered.bus.machine.arch=fullImagePrintContext before.bus.machine.arch :=
      (fullImage_print_context_execution pre2).trans (fullImage_print_context_execution pre).symm
    rw [al1,context1] at bios2
    let afterHead : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) name[index]}
    have sp1 : loadedState.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs1 .sp (by decide) (by decide)
    have sameSp : reentered.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := sp2.trans sp1
    have nextSi : reentered.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+(index+1)) := by
      rw [regs2 .si (by decide) (by decide) (by decide),si1];congr 1
    obtain ⟨count,final,events3,run3,core3,bios3,ip3,sp3,si3,pair3,regs3,segments3,pre3,data3,stub3,words3,quiet3,keyboard3⟩ :=
      ih (index+1) afterHead reentered keyboardCursor (by omega) pre2 data2 stub2 ⟨keyboard2.queue,keyboard2.code,keyboard2.vector,keyboard2.stub⟩ ip2 nextSi {quiet2 with inputs:=rfl}
    rw [context2] at bios3
    have decomposition : name.drop index=name[index]::name.drop (index+1) := List.drop_eq_getElem_cons inside
    have observed : SectorLisp.X86.BiosExecution
        (3+(if name[index]=BitVec.ofNat 8 13 then 22 else 16)+count)
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop index)}
        ((AssemblyPrinter.nameRequests (fullImagePrintContext before.bus.machine.arch) (name.drop index)).map SectorLisp.X86.BiosEvent.teletype) := by
      rw [decomposition]
      have combined := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append bios1 bios2) bios3
      simpa only [afterHead,AssemblyPrinter.nameRequests,List.flatMap_cons,List.map_append,List.nil_append,List.append_assoc] using combined
    have headPair : SectorLisp.X86.printRegistersOf reentered.bus.machine.arch=
        AssemblyPrinter.putCharacter (SectorLisp.X86.printRegistersOf before.bus.machine.arch) name[index] := by
      change (⟨reentered.bus.machine.arch.regs .ax,reentered.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=_
      rw [pair2,al1]
      simp only [AssemblyPrinter.putCharacter,SectorLisp.X86.printRegistersOf,regs1 .dx (by decide) (by decide)]
    have pair : SectorLisp.X86.printRegistersOf final.bus.machine.arch=
        AssemblyPrinter.nameRegisters (name.drop index) (SectorLisp.X86.printRegistersOf before.bus.machine.arch) := by
      rw [decomposition,AssemblyPrinter.nameRegisters,←headPair];exact pair3
    have caller (wordOffset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤wordOffset.toNat) (bounded : wordOffset.toNat+1<32768) :
        SectorLisp.X86.loadWord reentered.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset :=
      (words2 wordOffset (by rw [sp1];exact above) bounded).trans (words1 wordOffset)
    exact ⟨_,final,_,RunControl.steps_trans run1 (RunControl.steps_trans run2 run3),SectorLisp.X86.bios_execution_steps observed,observed,
      by rw [ip3,sameSp];exact caller _ (Nat.le_refl _) pre.room.upper,by rw [sp3,sameSp],si3,pair,
      fun reg ax dx si sp => (regs3 reg ax dx si sp).trans ((regs2 reg ax dx sp).trans (regs1 reg ax si)),
      segments3.trans (segments2.trans segments1),pre3,data3,stub3,
      fun wordOffset above bounded => (words3 wordOffset (by rw [sameSp];exact above) bounded).trans (caller wordOffset above bounded),
      {quiet3 with inputs:=quiet3.inputs.trans (quiet2.inputs.trans ready1.inputs)},
      ⟨keyboard3.queue,keyboard3.code,keyboard3.vector,keyboard3.stub⟩⟩

theorem fullCompile_print_name_suffix_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {offset index limit reserve : Nat} {name : List Byte} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=174) (found : AssemblyConcrete.runtimeNames semantic offset=some name)
    (inside : index≤name.length) (si : before.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+index))
    (nativeReserve : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImagePrintNameSuffixKeyboardExecution image semantic before world offset index name limit reserve keyboardCursor environment profiles haltProfile waitProfile :=
  fullCompile_print_name_suffix_keyboard_induction auxiliary testAuxiliary profiles haltProfile waitProfile compiled found nativeReserve platform
    (name.length-index) index world before keyboardCursor (by omega) pre data stub keyboard entry si quiet
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_print_name_suffix_keyboard_induction
#print axioms SlispCompiler.Correctness.fullCompile_print_name_suffix_keyboard_events
