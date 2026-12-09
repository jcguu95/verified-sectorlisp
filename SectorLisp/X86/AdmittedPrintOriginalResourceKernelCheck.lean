import SectorLisp.X86.PrintPutCharacterObserved
import SectorLisp.X86.PrintDottedCharacterObserved
import SectorLisp.X86.PrintDottedAtomObserved
import SectorLisp.X86.KeyboardContextTransportKernelCheck
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.AdmittedCpuGcLeafKernelCheck
import SectorLisp.X86.PutCharCrBoundedUntil
import SectorLisp.X86.PrintCharacterFirstReturn
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.PrintAtomCallObservedSegment
import SectorLisp.X86.PrintCellObserved
import SectorLisp.X86.PrintNameEmptyFirstReturn
import SectorLisp.X86.PrintNameHead
import SectorLisp.X86.PrintAtomBoundedUntil
import SectorLisp.X86.PrintNameHeadObserved
import SectorLisp.X86.PrintAtomProcedure
import SectorLisp.X86.PrintNameObservedFirstReturn
import SectorLisp.X86.PrintObservedGoals
import SectorLisp.X86.PrintAtomReturn
import SectorLisp.X86.PrintAtomObservedFirstReturn
import SectorLisp.X86.PrintListConsObserved
import SectorLisp.X86.PrintListDottedObserved
import SectorLisp.X86.PrintDottedTailObserved
import SectorLisp.X86.PrintListTailObserved
import SectorLisp.X86.PrintListCloseObserved
import SectorLisp.X86.PrintAtomObservedGoal
import SectorLisp.X86.PrintListNilObserved
import SectorLisp.X86.BiosExecutionInversion
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.PrintArgumentsDispatch
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedApplyPrintPrefixKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedSpCutKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.ApplyRuntimePrintSpareBios
import SectorLisp.X86.ApplyRuntimePrintSpareObserved
import SectorLisp.X86.RuntimeUniformIoBios
import SectorLisp.X86.PrintArgumentsMachineForward
import SectorLisp.X86.PrintArgumentsObserved
import SectorLisp.X86.PrintArgumentsEvalMemory
import SectorLisp.X86.PrintMachineForward
import SectorLisp.X86.PrintMachineObserved
import SectorLisp.X86.PrintMachineGoals
import SectorLisp.X86.PrintListNilCompletion
import SectorLisp.X86.PrintListConsCompletion
import SectorLisp.X86.PrintListDottedCompletion
import SectorLisp.X86.PrintCellEntry
import SectorLisp.X86.PrintDottedPrelude
import SectorLisp.X86.PrintArgumentsCrExecution
import SectorLisp.X86.PrintArgumentsNonempty
import SectorLisp.X86.PrintNameFrames
import SectorLisp.X86.PrintAtomSites

open SectorLisp.AssemblyConcrete SectorLisp.AssemblyPrinter SectorLisp.X86.ContextualFirmwareDesignDraft
open SectorLisp.X86.FirmwareAdmittedTransportDraft

namespace SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Current CPUChoices81 preserves the
actual same trace/frames and extracts the XOR AF. Real site certificates fix
CMP/JE successors without assuming a caller return or firmware completion. -/

theorem admitted_cr_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {st out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (bounded : (st.regs .sp).toNat≤ceiling) (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count st out world after events) :
    ∃ auxiliary remaining,
      count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (putLfState auxiliary (putCharDispatch st)) out world after events ∧
      Compatible (putLfState auxiliary (putCharDispatch st)) world ∧
      RuntimeCodeLoaded (putLfState auxiliary (putCharDispatch st)) ∧
      (putLfState auxiliary (putCharDispatch st)).ip=149 ∧
      readByteReg (putLfState auxiliary (putCharDispatch st)) .al=BitVec.ofNat 8 10 ∧
      (putLfState auxiliary (putCharDispatch st)).regs .sp=st.regs .sp := by
  have compareCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (putCharCompare st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code .compare entry,
      putCharSiteLength,putCharSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,putCharCompare]
  obtain ⟨compareAux,compareCount,compareCost,compareFrame,compareTail⟩ :=
    admitted_until_cpu_choices_head compareCert (Nat.not_lt_of_ge bounded) run
  have compareCompatible := transport.cpu initial ⟨compareAux,compareCert compareAux⟩ compareFrame
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareIp : (putCharCompare st).ip=155 := by
    change st.ip+2=155
    rw [entry]
    rfl
  have compareSp : (putCharCompare st).regs .sp=st.regs .sp := rfl
  have branchCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharCompare st)=
      some (putCharDispatch st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode compareCode .branch compareIp,
      putCharSiteLength,putCharSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,putCharDispatch]
  obtain ⟨branchAux,branchCount,branchCost,branchFrame,branchTail⟩ :=
    admitted_until_cpu_choices_head branchCert
      (by rw [compareSp]; exact Nat.not_lt_of_ge bounded) compareTail
  have dispatchCompatible := transport.cpu compareCompatible ⟨branchAux,branchCert branchAux⟩ branchFrame
  have dispatch := put_char_dispatch_execution code entry world
  have dispatchFrame := dispatch.2.2.2.1
  have dispatchSp : (putCharDispatch st).regs .sp=st.regs .sp := congrFun dispatchFrame.registers .sp
  have lfIp : (putCharDispatch st).ip=147 := by simpa only [if_pos cr] using dispatchFrame.entry
  have lfCr : readByteReg (putCharDispatch st) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [dispatchFrame.registers]
    exact cr
  have xorCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharDispatch st)=
      some (putLfState auxiliary (putCharDispatch st)) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode dispatch.2.2.1 .lf lfIp,
      putCharSiteLength,putCharSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,putLfState]
  obtain ⟨auxiliary,remaining,xorCost,xorFrame,tail⟩ :=
    admitted_until_cpu_choices_head xorCert
      (by rw [dispatchSp]; exact Nat.not_lt_of_ge bounded) branchTail
  have compatible := transport.cpu dispatchCompatible ⟨auxiliary,xorCert auxiliary⟩ xorFrame
  have lf := (put_lf_execution dispatch.2.2.1 lfIp world).1 auxiliary
  have lfFrame := put_lf_frame (putCharDispatch st) auxiliary
  exact ⟨auxiliary,remaining,by omega,tail,compatible,lf.2.2.2,lf.2.2.1,
    (put_lf_character auxiliary lfCr).1,
    (lfFrame.2.2.1 .sp (by decide)).trans dispatchSp⟩

end SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft.admitted_cr_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedEmptyNameObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Imports real PrintNameEmptyFirstReturn
and AdmittedTraceCutKernelCheck. The original SAME run remains intact; its
forward erasure calibrates the existing pure four-CPU empty-name theorem.
No firmware environment, raw-to-SAME conversion or chosen endpoint is used. -/
theorem admitted_print_name_empty_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {offset count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset [])
    (source : before.regs .si=BitVec.ofNat 16 offset) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary : Bool,
      count=4 ∧ out=execute .ret 1 (printAtomByte auxiliary before) ∧ events=[] ∧
      PrintNamePost context [] before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after := by
  obtain ⟨auxiliary,cost,endpoint,eventEmpty,post,cpu,bios⟩ :=
    print_name_empty_observed_first_return code entry direction upper rep represented source
      (admitted_until_erases run)
  exact ⟨auxiliary,cost,endpoint,eventEmpty,post,cpu,bios,bios_execution_observed bios,
    admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedEmptyNameObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEmptyNameObservedDraft.admitted_print_name_empty_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedNameByteObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real Runtime PrintAtomSites certificates
extract LODSB174/TEST175/JNE177 from the SAME observed trace. TEST's actual AF
is retained; pure PrintAtomBytePost only calibrates those actual CPU states. -/
theorem admitted_name_byte_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {st out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=174) (direction : st.flags.direction=false)
    (bounded : (st.regs .sp).toNat≤ceiling) (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count st out world after events) :
    ∃ auxiliary remaining,
      count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (printAtomByte auxiliary st) out world after events ∧
      Compatible (printAtomByte auxiliary st) world ∧
      PrintAtomBytePost st (printAtomByte auxiliary st) := by
  have loadCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (printAtomLoad st) := by
    intro auxiliary
    exact print_atom_site_step code .load entry auxiliary
  obtain ⟨loadAux,loadCount,loadCost,loadFrame,loadTail⟩ :=
    admitted_until_cpu_choices_head loadCert (Nat.not_lt_of_ge bounded) run
  have loadCompatible := transport.cpu initial ⟨loadAux,loadCert loadAux⟩ loadFrame
  have loaded := print_atom_load_post code entry direction
  have loadSp : (printAtomLoad st).regs .sp=st.regs .sp :=
    loaded.registers .sp (by decide) (by decide)
  have testCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (printAtomLoad st)=
      some (printByteTest auxiliary (printAtomLoad st)) := by
    intro auxiliary
    exact print_atom_site_step loaded.code .byteTest loaded.entry auxiliary
  obtain ⟨auxiliary,testCount,testCost,testFrame,testTail⟩ :=
    admitted_until_cpu_choices_head testCert
      (by rw [loadSp]; exact Nat.not_lt_of_ge bounded) loadTail
  have testCompatible := transport.cpu loadCompatible ⟨auxiliary,testCert auxiliary⟩ testFrame
  have testIp : (printByteTest auxiliary (printAtomLoad st)).ip=177 := by
    change (printAtomLoad st).ip+2=177
    rw [loaded.entry]
    rfl
  have testCode : RuntimeCodeLoaded (printByteTest auxiliary (printAtomLoad st)) := loaded.code
  have testSp : (printByteTest auxiliary (printAtomLoad st)).regs .sp=(printAtomLoad st).regs .sp := rfl
  have branchCert : ∀ branchAux, RuntimeCore.stepWithAuxiliary branchAux
      (printByteTest auxiliary (printAtomLoad st))=some (printAtomByte auxiliary st) := by
    intro branchAux
    exact print_atom_site_step testCode .loopBranch testIp branchAux
  obtain ⟨branchAux,remaining,branchCost,branchFrame,tail⟩ :=
    admitted_until_cpu_choices_head branchCert
      (by rw [testSp,loadSp]; exact Nat.not_lt_of_ge bounded) testTail
  have compatible := transport.cpu testCompatible ⟨branchAux,branchCert branchAux⟩ branchFrame
  have original := print_atom_byte_execution code entry direction auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,compatible,original.2.2⟩

end SectorLisp.X86.FirmwareAdmittedNameByteObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameByteObservedDraft.admitted_name_byte_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedNamePointerObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. TEST SI170 retains the actual AF,
JS172 fixes only its fetched instruction, not an atom/list result. Both heads
retain the original SAME suffix and actual CPU outside frames. -/
theorem admitted_name_pointer_two_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary remaining,
      count=2+remaining ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (printPointerDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printPointerDispatch auxiliary before) ∧
      PrintAtomControlFrame before (printPointerDispatch auxiliary before) ∧
      Compatible (printPointerDispatch auxiliary before) world := by
  have testCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=
      some (printPointerTest auxiliary before) := by
    intro auxiliary
    exact print_atom_site_step code .pointerTest entry auxiliary
  obtain ⟨auxiliary,testCount,testCost,testFrame,testTail⟩ :=
    admitted_until_cpu_choices_head testCert (Nat.not_lt_of_ge bounded) run
  have testCompatible := transport.cpu initial ⟨auxiliary,testCert auxiliary⟩ testFrame
  have testCode : RuntimeCodeLoaded (printPointerTest auxiliary before) := code
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  have testSp : (printPointerTest auxiliary before).regs .sp=before.regs .sp := rfl
  have branchCert : ∀ branchAuxiliary, RuntimeCore.stepWithAuxiliary branchAuxiliary
      (printPointerTest auxiliary before)=some (printPointerDispatch auxiliary before) := by
    intro branchAuxiliary
    exact print_atom_site_step testCode .listBranch testIp branchAuxiliary
  obtain ⟨branchAuxiliary,remaining,branchCost,branchFrame,tail⟩ :=
    admitted_until_cpu_choices_head branchCert
      (by rw [testSp]; exact Nat.not_lt_of_ge bounded) testTail
  have compatible := transport.cpu testCompatible
    ⟨branchAuxiliary,branchCert branchAuxiliary⟩ branchFrame
  have original := print_pointer_dispatch_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,original.2.1,original.2.2,compatible⟩

end SectorLisp.X86.FirmwareAdmittedNamePointerObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNamePointerObservedDraft.admitted_name_pointer_two_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Auxiliary printer subgoals preserve
the original PrintMachineResources, semantic pointers/registers/requests and
reserves. SAME first operational return is added explicitly; original posts,
heap and both execution models remain. These definitions close no case. -/
def AdmittedPrintObjectFirstReturnGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (pointer : Ptr) (registers outRegisters : PrintRegisters) (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=170 → before.regs .si=encodePtr pointer → PtrInHeap semantic.data.next pointer →
    printRegistersOf before=registers → Compatible before world →
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after (requests.map BiosEvent.teletype) ∧
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      observeBiosEvents world (requests.map BiosEvent.teletype)=some after ∧ Compatible out after

def AdmittedPrintObjectObservedGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (pointer : Ptr) (registers outRegisters : PrintRegisters) (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=170 → before.regs .si=encodePtr pointer → PtrInHeap semantic.data.next pointer →
    printRegistersOf before=registers → Compatible before world →
    ∀ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after

def AdmittedPrintListFirstReturnGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (address : Nat) (marker : Byte) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=124 → before.regs .si=encodeCell address → PtrInHeap semantic.data.next (.cell address) →
    readByteReg before .al=marker → before.regs .dx=registers.dx → Compatible before world →
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after (requests.map BiosEvent.teletype) ∧
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      observeBiosEvents world (requests.map BiosEvent.teletype)=some after ∧ Compatible out after

def AdmittedPrintListObservedGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (address : Nat) (marker : Byte) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=124 → before.regs .si=encodeCell address → PtrInHeap semantic.data.next (.cell address) →
    readByteReg before .al=marker → before.regs .dx=registers.dx → Compatible before world →
    ∀ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after

end SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft.AdmittedPrintObjectFirstReturnGoal
#print axioms SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft.AdmittedPrintObjectObservedGoal
#print axioms SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft.AdmittedPrintListFirstReturnGoal
#print axioms SectorLisp.X86.FirmwareAdmittedPrintGoalsDraft.AdmittedPrintListObservedGoal


namespace SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / UNCOMPILED. A decoded INT consumes the original admitted
service and retains the original admitted suffix. RuntimeCore CPU steps
cannot reinterpret this opcode. No firmware availability or chosen endpoint
is added, and no raw tail is upgraded. -/
theorem admitted_until_interrupt_service_head
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {vector : Byte}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ callCount remaining middle next event tailEvents,
      count=callCount+remaining ∧ events=event::tailEvents ∧
      AdmittedBiosCall Protected callCount before middle world next event ∧
      BiosVectorMatches vector event ∧
      AdmittedBiosUntil Protected halt remaining middle out next after tailEvents := by
  cases run with
  | done stopped => exact False.elim (active stopped)
  | cpu originalActive first frame tail =>
    obtain ⟨auxiliary,transition⟩ := first
    cases recognized : RuntimeCore.decode (fetch before) with
    | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at transition
    | some pair =>
      rcases pair with ⟨instruction,length⟩
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same
  | service originalActive call tail =>
    exact ⟨_,_,_,_,_,_,rfl,rfl,call,
      bios_machine_call_vector decoded (admitted_call_erases call),tail⟩

end SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft.admitted_until_interrupt_service_head


namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. Raise a parent SP ceiling on the same admitted
actualPrefix, preserving each actual CPU frame and firmware admission. -/

/-- A higher parent ceiling cannot stop before the lower child ceiling.
Only actualPrefix guards change; count, machines, worlds, events and admitted
service calls are exactly the original witnesses. -/
theorem AdmittedBiosPrefix.weaken_stack_ceiling {Protected : Address → Prop}
    {childCeiling parentCeiling count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (prefixRun : AdmittedBiosPrefix Protected
      (fun state => childCeiling<(state.regs .sp).toNat) count before out world after events)
    (bounded : childCeiling≤parentCeiling) :
    AdmittedBiosPrefix Protected
      (fun state => parentCeiling<(state.regs .sp).toNat) count before out world after events := by
  induction prefixRun with
  | zero st world => exact .zero st world
  | cpu active step frame tail ih =>
    exact .cpu (by change ¬parentCeiling<_; change ¬childCeiling<_ at active; omega) step frame ih
  | service active call tail ih =>
    exact .service (by change ¬parentCeiling<_; change ¬childCeiling<_ at active; omega) call ih

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.weaken_stack_ceiling


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsGoalsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Auxiliary PRINT159 goals retain
all original resources and encoded argument/first-pointer inputs. These are
printer subgoals, not replacements for the original eight evaluator goals. -/
def AdmittedPrintArgumentsFirstReturnGoal
    (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (arguments first : Ptr) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=159 → before.regs .si=encodePtr arguments → before.regs .di=encodePtr first →
    PtrInHeap semantic.data.next arguments → PtrInHeap semantic.data.next first →
    printRegistersOf before=registers → Compatible before world →
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after (requests.map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      observeBiosEvents world (requests.map BiosEvent.teletype)=some after ∧ Compatible out after

def AdmittedPrintArgumentsObservedGoal
    (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (arguments first : Ptr) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=159 → before.regs .si=encodePtr arguments → before.regs .di=encodePtr first →
    PtrInHeap semantic.data.next arguments → PtrInHeap semantic.data.next first →
    printRegistersOf before=registers → Compatible before world →
    ∀ count out after events,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsGoalsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsGoalsDraft.AdmittedPrintArgumentsFirstReturnGoal
#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsGoalsDraft.AdmittedPrintArgumentsObservedGoal


namespace SectorLisp.X86.FirmwareAdmittedListTailObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Each real131 tail CPU head is
extracted from the same original admitted run. Actual TEST auxiliary and
branch-control source are retained; compatibility follows the extracted frames.
No FirstReturn actualPrefix or raw trace is inverted. -/
/-- Invert an actual pinned list CPU instruction, retaining its observed AF,
same BIOS world/events and first-stop tail. -/
theorem admitted_print_list_until_cpu_head
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PrintListSite)
    (entry : before.ip=BitVec.ofNat 16 (printListSiteOffset site)) (active : ¬halt before)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before)
        out world after events ∧
      Compatible (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before) world := by
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (fun selected => print_list_site_step code site entry selected) active run
  exact ⟨auxiliary,remaining,cost,tail,
    transport.cpu initial ⟨auxiliary,print_list_site_step code site entry auxiliary⟩ frame⟩

/-- The same actual131 trace executes MOV AL32, POP SI, TEST and JS.
The stack ceiling excludes premature outer return at each input. Actual TEST
AF is retained; the saved stack word determines the sign branch. -/
theorem admitted_print_list_bounded_until_sign
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printListTailSign auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printListTailSign auxiliary before) ∧
      PrintListTailPost before (printListTailSign auxiliary before) ∧
      ArchitectureCore.Steps 4 before (printListTailSign auxiliary before) ∧
      BiosExecution 4 before (printListTailSign auxiliary before) world world [] ∧ Compatible (printListTailSign auxiliary before) world := by
  obtain ⟨spaceAuxiliary,spaceCount,spaceCost,spaceTail,spaceCompatible⟩ :=
    admitted_print_list_until_cpu_head transport code .space entry (excluded _ (by omega)) initial observed
  change AdmittedBiosUntil Protected halt spaceCount (printListTailSpace before) out world after events at spaceTail
  have spaceCode : RuntimeCodeLoaded (printListTailSpace before) := code
  have spaceIp : (printListTailSpace before).ip=133 := by
    change before.ip+2=133
    rw [entry]
    rfl
  have spaceSp : (printListTailSpace before).regs .sp=before.regs .sp := rfl
  obtain ⟨restoreAuxiliary,restoreCount,restoreCost,restoreTail,restoreCompatible⟩ :=
    admitted_print_list_until_cpu_head transport spaceCode .restoreTail spaceIp
      (excluded _ (by rw [spaceSp]; omega)) spaceCompatible spaceTail
  change AdmittedBiosUntil Protected halt restoreCount (printListTailRestore before) out world after events at restoreTail
  have restoreCode : RuntimeCodeLoaded (printListTailRestore before) := code
  have restoreIp : (printListTailRestore before).ip=134 := by
    change (printListTailSpace before).ip+1=134
    rw [spaceIp]
    rfl
  have restoreSp : (printListTailRestore before).regs .sp=before.regs .sp+2 := rfl
  have restoreBound : ((printListTailRestore before).regs .sp).toNat≤ceiling := by
    rw [restoreSp]
    change ((before.regs .sp).toNat+2)%65536≤ceiling
    omega
  obtain ⟨auxiliary,testCount,testCost,testTail,testCompatible⟩ :=
    admitted_print_list_until_cpu_head transport restoreCode .testTail restoreIp (excluded _ restoreBound) restoreCompatible restoreTail
  change AdmittedBiosUntil Protected halt testCount (printListTailTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printListTailTest auxiliary before) := code
  have testIp : (printListTailTest auxiliary before).ip=136 := by
    change (printListTailRestore before).ip+2=136
    rw [restoreIp]
    rfl
  have testSp : (printListTailTest auxiliary before).regs .sp=(printListTailRestore before).regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail,compatible⟩ :=
    admitted_print_list_until_cpu_head transport testCode .nextCons testIp
      (excluded _ (by simpa only [testSp] using restoreBound)) testCompatible testTail
  change AdmittedBiosUntil Protected halt remaining (printListTailSign auxiliary before) out world after events at tail
  have execution := print_list_tail_sign_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2.1,execution.2.2.2,execution.1,execution.2.1,compatible⟩

/-- For the actual nonnegative saved word, the same trace also executes JE138.
The original ZF decides NIL145 versus dotted-tail140 independently of TEST AF.
No target, successful child or output is supplied as a premise. -/
theorem admitted_print_list_bounded_until_empty
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (atomBound : (loadWord before .ss (before.regs .sp)).toNat<32768)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=5+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printListTailEmpty auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printListTailEmpty auxiliary before) ∧
      PrintListTailPost before (printListTailEmpty auxiliary before) ∧
      (printListTailEmpty auxiliary before).ip=
        (if loadWord before .ss (before.regs .sp)=0 then 145 else 140) ∧
      ArchitectureCore.Steps 5 before (printListTailEmpty auxiliary before) ∧
      BiosExecution 5 before (printListTailEmpty auxiliary before) world world [] ∧ Compatible (printListTailEmpty auxiliary before) world := by
  obtain ⟨auxiliary,signCount,signCost,signTail,signCode,signPost,signCpu,signBios,signCompatible⟩ :=
    admitted_print_list_bounded_until_sign transport code entry upper bounded excluded initial observed
  have signIp : (printListTailSign auxiliary before).ip=138 := by
    simpa only [if_neg (show ¬32768≤(loadWord before .ss (before.regs .sp)).toNat from by omega)] using
      print_list_tail_sign_ip auxiliary entry
  have signBound : ((printListTailSign auxiliary before).regs .sp).toNat≤ceiling := by
    rw [signPost.stack]
    change ((before.regs .sp).toNat+2)%65536≤ceiling
    omega
  obtain ⟨branchAuxiliary,remaining,branchCost,tail,compatible⟩ :=
    admitted_print_list_until_cpu_head transport signCode .empty signIp (excluded _ signBound) signCompatible signTail
  change AdmittedBiosUntil Protected halt remaining (printListTailEmpty auxiliary before) out world after events at tail
  have execution := print_list_tail_empty_execution code entry auxiliary world atomBound
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2.1,execution.2.2.2.1,
    execution.2.2.2.2,execution.1,execution.2.1,compatible⟩

/-- The represented saved CDR, rather than a supplied branch result, selects
four real instructions for a cons or five for an atom. The same observed
remaining execution and every original typed-dispatch post are preserved. -/
theorem admitted_print_list_bounded_until_typed
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count next : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {tail : Ptr}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (capacity : next<8192) (bound : PtrInHeap next tail)
    (stored : loadWord before .ss (before.regs .sp)=encodePtr tail)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=printListTailCount tail+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printListTailState auxiliary before tail) out world after events ∧
      RuntimeCodeLoaded (printListTailState auxiliary before tail) ∧
      PrintListTailPost before (printListTailState auxiliary before tail) ∧
      (printListTailState auxiliary before tail).ip=printListTailTarget tail ∧
      (printListTailState auxiliary before tail).regs .si=encodePtr tail ∧
      ArchitectureCore.Steps (printListTailCount tail) before (printListTailState auxiliary before tail) ∧
      BiosExecution (printListTailCount tail) before (printListTailState auxiliary before tail) world world [] ∧ Compatible (printListTailState auxiliary before tail) world := by
  cases tail with
  | atom offset =>
    have offsetBound : offset<32768 := bound
    have wordBound : (loadWord before .ss (before.regs .sp)).toNat<32768 := by
      rw [stored]
      change offset%65536<32768
      omega
    obtain ⟨auxiliary,remaining,cost,remainder,outCode,post,target,cpu,bios,compatible⟩ :=
      admitted_print_list_bounded_until_empty transport code entry upper bounded excluded wordBound initial observed
    have typed := print_list_tail_typed_execution code entry capacity bound stored auxiliary world
    exact ⟨auxiliary,remaining,cost,remainder,typed.2.2.1,typed.2.2.2.1,
      typed.2.2.2.2.1,typed.2.2.2.2.2,typed.1,typed.2.1,compatible⟩
  | cell address =>
    obtain ⟨auxiliary,remaining,cost,remainder,outCode,post,cpu,bios,compatible⟩ :=
      admitted_print_list_bounded_until_sign transport code entry upper bounded excluded initial observed
    have typed := print_list_tail_typed_execution code entry capacity bound stored auxiliary world
    exact ⟨auxiliary,remaining,cost,remainder,typed.2.2.1,typed.2.2.2.1,
      typed.2.2.2.2.1,typed.2.2.2.2.2,typed.1,typed.2.1,compatible⟩


end SectorLisp.X86.FirmwareAdmittedListTailObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListTailObservedCurrentDraft.admitted_print_list_bounded_until_typed


namespace SectorLisp.X86.FirmwareAdmittedNameBytePrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real PrintAtomSites and
PrintAtomDispatch supply actual byte certificates and pure frames;
PrefixAppend combines only genuinely admitted CPU edges. -/
private theorem name_cpu_readonly (site : PrintAtomSite) (auxiliary : Bool) (st : State)
    (notCall : site ≠ .call) :
    (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st).memory=st.memory ∧
    (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st).segments=st.segments := by
  have keepIp (target : Word) : (setIp st target).memory=st.memory ∧
      (setIp st target).segments=st.segments := ⟨rfl,rfl⟩
  cases site <;> first
    | contradiction
    | exact ⟨rfl,rfl⟩
    | (simp only [printAtomSiteInstruction,printAtomSiteLength,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,execute]
       split <;> exact keepIp _)

private theorem name_cpu_stack (site : PrintAtomSite) (auxiliary : Bool) (st : State)
    (notCall : site ≠ .call) (notRet : site ≠ .ret) :
    (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st).regs .sp=st.regs .sp := by
  cases site <;> first
    | contradiction
    | rfl
    | (simp only [printAtomSiteInstruction,printAtomSiteLength,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,execute,lodsbData,writeByteReg,
        byteRegWord,byteRegHigh,setReg,setIp]
       first | rfl | (split <;> rfl))

theorem admitted_name_cpu_one_prefix
    {Protected : Address → Prop} {st : State} {ceiling : Nat}
    (world : BiosWorld) (code : RuntimeCodeLoaded st) (site : PrintAtomSite)
    (entry : st.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (notCall : site ≠ .call) (notRet : site ≠ .ret)
    (auxiliary : Bool) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      1 st (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st)
      world world [] ∧
    RuntimeCodeLoaded (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) ∧
    (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st).regs .sp=st.regs .sp := by
  have frame := name_cpu_readonly site auxiliary st notCall
  have outside : OutsideInterpreterWriteFrame st
      (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) := by
    intro point protection
    exact congrFun frame.1 point
  have outputCode : RuntimeCodeLoaded
      (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) := by
    intro index inside
    simpa only [frame.1,frame.2] using code index inside
  exact ⟨.cpu (by omega) ⟨auxiliary,print_atom_site_step code site entry auxiliary⟩ outside (.zero _ _),
    outputCode,name_cpu_stack site auxiliary st notCall notRet⟩

theorem admitted_name_byte_three_prefix
    {Protected : Address → Prop} {st : State} {ceiling : Nat}
    (world : BiosWorld) (code : RuntimeCodeLoaded st) (entry : st.ip=174)
    (direction : st.flags.direction=false) (auxiliary : Bool)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (printAtomByte auxiliary st) world world [] ∧
    RuntimeCodeLoaded (printAtomByte auxiliary st) ∧
    PrintAtomBytePost st (printAtomByte auxiliary st) := by
  have loaded := print_atom_load_post code entry direction
  obtain ⟨first,loadCode,loadSp⟩ := admitted_name_cpu_one_prefix
    (Protected := Protected) world code .load entry (by decide) (by decide) false bounded
  change AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
    1 st (printAtomLoad st) world world [] at first
  change (printAtomLoad st).regs .sp=st.regs .sp at loadSp
  obtain ⟨second,testCode,testSp⟩ := admitted_name_cpu_one_prefix
    (Protected := Protected) world loaded.code .byteTest loaded.entry (by decide) (by decide) auxiliary
    (by rw [loadSp]; exact bounded)
  change AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
    1 (printAtomLoad st) (printByteTest auxiliary (printAtomLoad st)) world world [] at second
  change RuntimeCodeLoaded (printByteTest auxiliary (printAtomLoad st)) at testCode
  change (printByteTest auxiliary (printAtomLoad st)).regs .sp=(printAtomLoad st).regs .sp at testSp
  have testIp : (printByteTest auxiliary (printAtomLoad st)).ip=177 := by
    change (printAtomLoad st).ip+2=177
    rw [loaded.entry]
    rfl
  obtain ⟨third,dispatchCode,dispatchSp⟩ := admitted_name_cpu_one_prefix
    (Protected := Protected) world testCode .loopBranch testIp (by decide) (by decide) false
    (by rw [testSp,loadSp]; exact bounded)
  change AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
    1 (printByteTest auxiliary (printAtomLoad st)) (printAtomByte auxiliary st) world world [] at third
  have original := print_atom_byte_execution code entry direction auxiliary world
  exact ⟨by simpa only [List.nil_append] using (first.append_prefix second).append_prefix third,
    original.2.2.code,original.2.2⟩

end SectorLisp.X86.FirmwareAdmittedNameBytePrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameBytePrefixDraft.admitted_name_cpu_one_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedNameBytePrefixDraft.admitted_name_byte_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. CALL167 stores actual return170 at
SP-2. Both store bytes lie inside the interpreter region by original bounds;
no supplied write-frame or callee success is assumed. -/
theorem admitted_name_call_one_prefix_resources
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (printAtomCall before) world world [] ∧
    RuntimeCodeLoaded (printAtomCall before) ∧ (printAtomCall before).ip=149 ∧
    InterruptLayout (printAtomCall before) ∧ PrintContextRep context (printAtomCall before) ∧
    SymbolName (printAtomCall before) offset name ∧
    loadWord (printAtomCall before) .ss ((printAtomCall before).regs .sp)=170 ∧
    (printAtomCall before).regs .sp=before.regs .sp-2 ∧
    (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
      loadWord (printAtomCall before) .ss caller=loadWord before .ss caller) ∧
    Compatible (printAtomCall before) world := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext : PrintContextRep context (printAtomCall before) := by
    constructor
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/256)=context.page
      rw [registers.2.1 .bx (by decide)]
      exact rep.page
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/1)=context.color
      rw [registers.2.1 .bx (by decide)]
      exact rep.color
  have calledName := print_atom_call_name represented entry ds ss (by omega) upper (by omega)
  have outside : OutsideInterpreterWriteFrame before (printAtomCall before) := by
    intro point beyond
    apply print_atom_call_byte_frame entry ss (by omega) upper
    rcases beyond with beforeBoot | afterInterpreter
    · left
      omega
    · right
      omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (printAtomCall before) world world [] :=
    .cpu (by omega) ⟨false,print_atom_site_step code .call entry false⟩ outside (.zero _ _)
  exact ⟨actualPrefix,calledCode,calledIp,calledLayout,calledContext,calledName,
    print_atom_call_return_word entry,registers.1,
    (fun caller above bound => print_atom_call_caller_word entry ss (by omega) upper above bound),
    AdmittedBiosPrefix.compatible transport actualPrefix initial⟩

end SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft.admitted_name_call_one_prefix_resources


namespace SectorLisp.X86.FirmwareAdmittedListPreludeFirstDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual124 PUSH stores encodedCDR,
126 MOV reads CAR from post-PUSH RAM,128 CALL saves131 and reaches167.
Original MachineHeap and stack layout derive all resources independently of
any recursive printer result or supplied successful trace. -/
theorem admitted_print_list_head_three_prefix
    {Protected : Address → Prop} {before : State} {heap : Heap} {next address ceiling : Nat}
    {car cdr : Ptr} (world : BiosWorld)
    (rep : MachineHeap before heap next) (cell : heap address=some (car,cdr))
    (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2)
    (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (printListHeadCall before) world world [] ∧
    ArchitectureCore.Steps 3 before (printListHeadCall before) ∧
    BiosExecution 3 before (printListHeadCall before) world world [] ∧
    RuntimeCodeLoaded (printListHeadCall before) ∧ MachineHeap (printListHeadCall before) heap next ∧
    (printListHeadCall before).ip=167 ∧ (printListHeadCall before).regs .si=encodePtr car ∧
    loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr ∧
    loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 ∧
    ((printListHeadCall before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := by
    simpa only [←two] using word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp).toNat-4 := by
    have second := word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
    rw [←two,firstNat] at second
    omega
  have pushLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushCode : RuntimeCodeLoaded (printListSaveTail before) :=
    push_runtime_loaded code pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushIp : (printListSaveTail before).ip=126 := by
    change before.ip+2=126
    rw [entry]
    rfl
  have loadCode : RuntimeCodeLoaded (printListLoadHead before) := pushCode
  have loadIp : (printListLoadHead before).ip=128 := by
    change (printListSaveTail before).ip+2=128
    rw [pushIp]
    rfl
  have pushSp : (printListSaveTail before).regs .sp=before.regs .sp-2 := rfl
  have loadSp : (printListLoadHead before).regs .sp=before.regs .sp-2 := rfl
  have firstFrame : OutsideInterpreterWriteFrame before (printListSaveTail before) := by
    intro point outside
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
      (readOperand before (.memory ⟨some .bx,some .si,0,.ds⟩)) point=before.memory point
    rw [ss]
    exact boot_word_frame before.memory (before.regs .sp-2)
      (readOperand before (.memory ⟨some .bx,some .si,0,.ds⟩))
      (by rw [firstNat]; omega) point outside
  have secondFrame : OutsideInterpreterWriteFrame (printListSaveTail before) (printListLoadHead before) := by
    intro point outside
    rfl
  have thirdFrame : OutsideInterpreterWriteFrame (printListLoadHead before) (printListHeadCall before) := by
    intro point outside
    change write16 (printListLoadHead before).memory
      (physical (before.segments .ss) (before.regs .sp-2-2))
      ((printListLoadHead before).ip+3) point=(printListLoadHead before).memory point
    rw [ss]
    exact boot_word_frame (printListLoadHead before).memory (before.regs .sp-2-2)
      ((printListLoadHead before).ip+3) (by rw [secondNat]; omega) point outside
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      3 before (printListHeadCall before) world world [] :=
    .cpu (by omega) ⟨false,print_list_site_step code .saveTail entry false⟩ firstFrame
      (.cpu (by change ¬ceiling<((printListSaveTail before).regs .sp).toNat; rw [pushSp,firstNat]; omega)
        ⟨false,print_list_site_step pushCode .head pushIp false⟩ secondFrame
        (.cpu (by change ¬ceiling<((printListLoadHead before).regs .sp).toNat; rw [loadSp,firstNat]; omega)
          ⟨false,print_list_site_step loadCode .callHead loadIp false⟩ thirdFrame (.zero _ _)))
  obtain ⟨cpu,bios,outputCode,outputHeap,target,head,tail,saved⟩ :=
    print_list_head_prelude_execution rep cell code entry cs ss lower upper source bx world
  exact ⟨actualPrefix,cpu,bios,outputCode,outputHeap,target,head,tail,saved,
    by rw [(print_list_head_registers before).1,secondNat]⟩

end SectorLisp.X86.FirmwareAdmittedListPreludeFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListPreludeFirstDraft.admitted_print_list_head_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Independent environment evidence retains the
actual first outer IRET and protected bytes. Neither witness contains a Lisp
result, interpreter endpoint or desired rendered output. No inhabitant or
physical firmware availability is asserted by these conditional constructors. -/
structure AdmittedKeyboardFirmwareWitness (Protected : Address → Prop) (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  key : BiosKey
  valid : FlagsImage before.flags image
  body : FirstIretFirmwareBody firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited
  service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world after (.keyboard key)
  abi : KeyboardFirmwareFrame before exited image
  frame : FirmwareByteFrame Protected before (iretData exited)

structure AdmittedTeletypeFirmwareWitness (Protected : Address → Prop) (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  request : TeletypeRequest
  valid : FlagsImage before.flags image
  body : FirstIretFirmwareBody firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited
  service : BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world after (.teletype request)
  abi : PutCharFirmwareFrame before exited image
  frame : FirmwareByteFrame Protected before (iretData exited)

def AdmittedKeyboardFirmwareWitness.toRawWitness
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedKeyboardFirmwareWitness Protected before world) : KeyboardFirmwareWitness before world :=
  { image := witness.image, firmwareCount := witness.firmwareCount, exited := witness.exited, after := witness.after, key := witness.key, valid := witness.valid, firmware := first_iret_body_steps witness.body, returned := first_iret_body_returned witness.body, service := witness.service, abi := witness.abi }

def AdmittedTeletypeFirmwareWitness.toRawWitness
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedTeletypeFirmwareWitness Protected before world) : TeletypeFirmwareWitness before world :=
  { image := witness.image, firmwareCount := witness.firmwareCount, exited := witness.exited, after := witness.after, request := witness.request, valid := witness.valid, firmware := first_iret_body_steps witness.body, returned := first_iret_body_returned witness.body, service := witness.service, abi := witness.abi }

theorem admitted_keyboard_firmware_witness_call
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedKeyboardFirmwareWitness Protected before world)
    (layout : InterruptLayout before) (code : RuntimeCodeLoaded before) (entry : before.ip=98) :
    AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.keyboard witness.key) ∧
    GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have call : AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.keyboard witness.key) :=
    .run layout decoded witness.valid witness.body witness.service rfl witness.abi witness.frame
  have actual := keyboard_firmware_witness_execution witness.toRawWitness layout code entry
  exact ⟨call,actual.2.2⟩

theorem admitted_teletype_firmware_witness_call
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedTeletypeFirmwareWitness Protected before world)
    (layout : InterruptLayout before) (code : RuntimeCodeLoaded before) (entry : before.ip=151) :
    AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.teletype witness.request) ∧
    PutCharBiosPost before (iretData witness.exited) witness.request world witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  have call : AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.teletype witness.request) :=
    .run layout decoded witness.valid witness.body witness.service rfl witness.abi witness.frame
  have actual := teletype_firmware_witness_execution witness.toRawWitness layout code entry
  exact ⟨call,actual.2.2⟩

/-- A constructed admitted service can be used as a parent actualPrefix without
claiming that the service return is the interpreter's procedure return. -/
theorem admitted_service_call_one_prefix
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (active : ¬halt before) (call : AdmittedBiosCall Protected count before out world after event) :
    AdmittedBiosPrefix Protected halt count before out world after [event] := by
  simpa only [Nat.add_zero] using AdmittedBiosPrefix.service active call (AdmittedBiosPrefix.zero out after)

end SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_keyboard_firmware_witness_call
#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_teletype_firmware_witness_call
#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_service_call_one_prefix


namespace SectorLisp.X86.FirmwareAdmittedListTailCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Cons executes four CPU edges; NIL and dotted atoms
execute five. The saved tail and original resources determine the typed target.
Every edge has its own actual memory-free action frame. -/

private theorem tail_four_prepend
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {before out : State} {world after : BiosWorld}
    {events : List BiosEvent} {remaining ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131) (auxiliary : Bool)
    (initial : Compatible before world)
    (beforeBound : (before.regs .sp).toNat≤ceiling)
    (restoredBound : (before.regs .sp+2).toNat≤ceiling)
    (suffix : AdmittedBiosPrefix Protected
      (fun state => ceiling<(state.regs .sp).toNat) remaining
      (printListTailSign auxiliary before) out world after events) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      (4+remaining) before out world after events ∧
    Compatible (printListTailSign auxiliary before) world := by
  have spaceCode : RuntimeCodeLoaded (printListTailSpace before) := code
  have restoreCode : RuntimeCodeLoaded (printListTailRestore before) := code
  have testCode : RuntimeCodeLoaded (printListTailTest auxiliary before) := code
  have spaceIp : (printListTailSpace before).ip=133 := by
    change before.ip+2=133
    rw [entry]
    rfl
  have restoreIp : (printListTailRestore before).ip=134 := by
    change (printListTailSpace before).ip+1=134
    rw [spaceIp]
    rfl
  have testIp : (printListTailTest auxiliary before).ip=136 := by
    change (printListTailRestore before).ip+2=136
    rw [restoreIp]
    rfl
  have s0 : RuntimeCore.Step before (printListTailSpace before) :=
    ⟨false,print_list_site_step code .space entry false⟩
  have s1 : RuntimeCore.Step (printListTailSpace before) (printListTailRestore before) :=
    ⟨false,print_list_site_step spaceCode .restoreTail spaceIp false⟩
  have s2 : RuntimeCore.Step (printListTailRestore before) (printListTailTest auxiliary before) :=
    ⟨auxiliary,print_list_site_step restoreCode .testTail restoreIp auxiliary⟩
  have s3 : RuntimeCore.Step (printListTailTest auxiliary before) (printListTailSign auxiliary before) :=
    ⟨false,print_list_site_step testCode .nextCons testIp false⟩
  have f0 : OutsideInterpreterWriteFrame before (printListTailSpace before) := by
    intro point outside
    rfl
  have f1 : OutsideInterpreterWriteFrame (printListTailSpace before) (printListTailRestore before) := by
    intro point outside
    rfl
  have f2 : OutsideInterpreterWriteFrame (printListTailRestore before) (printListTailTest auxiliary before) := by
    intro point outside
    rfl
  have f3 : OutsideInterpreterWriteFrame (printListTailTest auxiliary before) (printListTailSign auxiliary before) := by
    intro point outside
    simp only [printListTailSign,execute]
    split <;> rfl
  have spaceSp : (printListTailSpace before).regs .sp=before.regs .sp := rfl
  have restoreSp : (printListTailRestore before).regs .sp=before.regs .sp+2 := rfl
  have testSp : (printListTailTest auxiliary before).regs .sp=before.regs .sp+2 := rfl
  have g0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have g1 : ¬ceiling<((printListTailSpace before).regs .sp).toNat := by
    rw [spaceSp]
    omega
  have g2 : ¬ceiling<((printListTailRestore before).regs .sp).toNat := by
    rw [restoreSp]
    omega
  have g3 : ¬ceiling<((printListTailTest auxiliary before).regs .sp).toNat := by
    rw [testSp]
    omega
  have c0 := transport.cpu initial s0 f0
  have c1 := transport.cpu c0 s1 f1
  have c2 := transport.cpu c1 s2 f2
  have c3 := transport.cpu c2 s3 f3
  have actual := AdmittedBiosPrefix.cpu g0 s0 f0
    (AdmittedBiosPrefix.cpu g1 s1 f1
      (AdmittedBiosPrefix.cpu g2 s2 f2
        (AdmittedBiosPrefix.cpu g3 s3 f3 suffix)))
  exact ⟨by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual,c3⟩

/-- Original full typed tail resources/post plus an actual SAME actualPrefix.
The head post is a previously derived inductive boundary, not an assumed
successful successor trace. Its saved CDR and stack equation supply all
branch inputs and the original parent ceiling. -/
theorem compatible_print_tail_resources_execution
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {parentReserve headReserve : Nat} {registers : PrintRegisters}
    {requests : List TeletypeRequest} {origin middle : State}
    {world between : BiosWorld} {tail : Ptr}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (head : PrintListHeadPost context headReserve registers requests (encodePtr tail)
      origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (tailBound : PtrInHeap semantic.data.next tail) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve) (auxiliary : Bool)
    (initial : Compatible middle between) :
    AdmittedBiosPrefix Protected
      (fun state => (origin.regs .sp).toNat<(state.regs .sp).toNat)
      (printListTailCount tail) middle (printListTailState auxiliary middle tail)
      between between [] ∧
    ArchitectureCore.Steps (printListTailCount tail) middle (printListTailState auxiliary middle tail) ∧
    BiosExecution (printListTailCount tail) middle (printListTailState auxiliary middle tail) between between [] ∧
    PrintMachineResources context semantic names parentReserve (printListTailState auxiliary middle tail) ∧
    PrintListTailPost middle (printListTailState auxiliary middle tail) ∧
    (printListTailState auxiliary middle tail).ip=printListTailTarget tail ∧
    (printListTailState auxiliary middle tail).regs .sp=origin.regs .sp ∧
    (printListTailState auxiliary middle tail).regs .si=encodePtr tail ∧
    Compatible (printListTailState auxiliary middle tail) between := by
  have original := print_tail_resources_execution resources head headHeap tailBound headMinimum budget auxiliary
  have originalLower := resources.lower
  have originalUpper := resources.upper
  have lower : 524≤(origin.regs .sp).toNat := by omega
  have middleNat : (middle.regs .sp).toNat=(origin.regs .sp).toNat-2 := by
    rw [head.stack]
    change (origin.regs .sp-BitVec.ofNat 16 2).toNat=(origin.regs .sp).toNat-2
    exact word_decrement_toNat (origin.regs .sp) 2 (by omega)
  have cancel : middle.regs .sp+2=origin.regs .sp := by
    rw [head.stack]
    apply BitVec.eq_of_toNat_eq
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    have bounded := (origin.regs .sp).isLt
    omega
  have beforeBound : (middle.regs .sp).toNat≤(origin.regs .sp).toNat := by omega
  have restoredBound : (middle.regs .sp+2).toNat≤(origin.regs .sp).toNat := by
    rw [cancel]
    exact Nat.le_refl _
  have four := tail_four_prepend transport head.code head.entry auxiliary initial beforeBound restoredBound
    (AdmittedBiosPrefix.zero (printListTailSign auxiliary middle) between)
  have actual : AdmittedBiosPrefix Protected
      (fun state => (origin.regs .sp).toNat<(state.regs .sp).toNat)
      (printListTailCount tail) middle (printListTailState auxiliary middle tail) between between [] ∧
      Compatible (printListTailState auxiliary middle tail) between := by
    cases tail with
    | cell address => exact four
    | atom offset =>
      have signRun := print_list_tail_sign_execution head.code head.entry auxiliary between
      have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.atom offset) := by
        rw [head.stack]
        exact head.savedTail
      have wordBound : (loadWord middle .ss (middle.regs .sp)).toNat<32768 := by
        rw [stored]
        change offset%65536<32768
        have atomBound : offset<32768 := tailBound
        omega
      have signIp : (printListTailSign auxiliary middle).ip=138 := by
        simpa only [if_neg (show ¬32768≤(loadWord middle .ss (middle.regs .sp)).toNat from by omega)] using
          print_list_tail_sign_ip auxiliary head.entry
      have last : RuntimeCore.Step (printListTailSign auxiliary middle) (printListTailEmpty auxiliary middle) :=
        ⟨false,print_list_site_step signRun.2.2.1 .empty signIp false⟩
      have frame : OutsideInterpreterWriteFrame (printListTailSign auxiliary middle)
          (printListTailEmpty auxiliary middle) := by
        intro point outside
        simp only [printListTailEmpty,execute]
        split <;> rfl
      have active : ¬(origin.regs .sp).toNat<((printListTailSign auxiliary middle).regs .sp).toNat := by
        rw [signRun.2.2.2.stack,cancel]
        omega
      have fifth : AdmittedBiosPrefix Protected
          (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
          1 (printListTailSign auxiliary middle) (printListTailEmpty auxiliary middle) between between [] :=
        AdmittedBiosPrefix.cpu active last frame
        (AdmittedBiosPrefix.zero (printListTailEmpty auxiliary middle) between)
      have five := tail_four_prepend transport head.code head.entry auxiliary initial beforeBound restoredBound fifth
      exact ⟨five.1,transport.cpu four.2 last frame⟩
  exact ⟨actual.1,original.1,original.2.1,original.2.2.1,original.2.2.2.1,
    original.2.2.2.2.1,original.2.2.2.2.2.1,original.2.2.2.2.2.2,actual.2⟩

end SectorLisp.X86.FirmwareAdmittedListTailCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListTailCurrentDraft.compatible_print_tail_resources_execution


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Three actual CPU edges preserve the real
TEST auxiliary choice and derive the zero/nonzero branch from original SI.
This dispatch does not assume a printer child or a successful whole return. -/
theorem admitted_print_arguments_dispatch_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (printArgumentsBranch auxiliary before) world world [] ∧
    PrintArgumentsControlPost before (printArgumentsBranch auxiliary before) ∧
    RuntimeCodeLoaded (printArgumentsBranch auxiliary before) ∧
    (printArgumentsBranch auxiliary before).ip=(if before.regs .si=0 then 165 else 170) ∧
    Compatible (printArgumentsBranch auxiliary before) world := by
  have exchangeIp : (printArgumentsExchange before).ip=161 := by
    change before.ip+2=161
    rw [entry]
    rfl
  have testIp : (printArgumentsTest auxiliary before).ip=163 := by
    change (printArgumentsExchange before).ip+2=163
    rw [exchangeIp]
    rfl
  have exchangeCode : RuntimeCodeLoaded (printArgumentsExchange before) := code
  have testCode : RuntimeCodeLoaded (printArgumentsTest auxiliary before) := code
  have exchangeStack : (printArgumentsExchange before).regs .sp=before.regs .sp := rfl
  have testStack : (printArgumentsTest auxiliary before).regs .sp=before.regs .sp := rfl
  have firstFrame : OutsideInterpreterWriteFrame before (printArgumentsExchange before) := by
    intro point outside
    rfl
  have secondFrame : OutsideInterpreterWriteFrame (printArgumentsExchange before)
      (printArgumentsTest auxiliary before) := by
    intro point outside
    rfl
  have thirdFrame : OutsideInterpreterWriteFrame (printArgumentsTest auxiliary before)
      (printArgumentsBranch auxiliary before) := by
    intro point outside
    change (execute (.branch .notEqual (BitVec.ofNat 16 5)) 2 (printArgumentsTest auxiliary before)).memory point=_
    simp only [execute]
    split <;> rfl
  have genuine : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (printArgumentsBranch auxiliary before) world world [] :=
    .cpu (by omega) ⟨false,print_arguments_site_step code .exchange entry false⟩ firstFrame
      (.cpu (by change ¬ceiling<((printArgumentsExchange before).regs .sp).toNat; rw [exchangeStack]; omega)
        ⟨auxiliary,print_arguments_site_step exchangeCode .testMarker exchangeIp auxiliary⟩ secondFrame
        (.cpu (by change ¬ceiling<((printArgumentsTest auxiliary before).regs .sp).toNat; rw [testStack]; omega)
          ⟨false,print_arguments_site_step testCode .branch testIp false⟩ thirdFrame (.zero _ _)))
  have pure := print_arguments_dispatch_execution code entry auxiliary world
  exact ⟨genuine,pure.2.2.2.1,pure.2.2.1,pure.2.2.2.2,genuine.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsDispatchDraft.admitted_print_arguments_dispatch_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedCellObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedNamePointerObservedDraft FirmwareAdmittedListTailObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original SAME170 TEST auxiliary and
JS172/MOV122 suffix are extracted. Original uniform ListObserved receives
full derived resources and SAME124 trace. No FirstReturn or raw inverse. -/
/-- Every actual170 cell classification actualPrefix executes TEST/JS/MOV122
with its observed TEST AF. The bounded encoded cell derives branch122 and
marker40/list124, complete original entry post and same remaining trace. -/
theorem admitted_print_cell_bounded_until_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {address : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170) (addressBound : address<8192)
    (source : before.regs .si=encodeCell address) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬(ceiling<(current.regs .sp).toNat))
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat) count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat) remaining (printCellListEntry auxiliary before) out world after events ∧
      PrintCellEntryPost before (printCellListEntry auxiliary before) ∧
      ArchitectureCore.Steps 3 before (printCellListEntry auxiliary before) ∧
      BiosExecution 3 before (printCellListEntry auxiliary before) world world [] ∧ Compatible (printCellListEntry auxiliary before) world := by
  obtain ⟨auxiliary,pointerCount,pointerCost,pointerTail,pointerCode,pointerFrame,pointerCompatible⟩ :=
    admitted_name_pointer_two_observed_suffix transport code entry bounded initial observed
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  have high : 32768≤(before.regs .si).toNat := by
    rw [source]
    change 32768≤(encodeCell address).toNat
    rw [encodeCell_toNat addressBound]
    omega
  have sign : (printPointerTest auxiliary before).flags.sign=true := by
    change decide (32768≤(before.regs .si &&& before.regs .si).toNat)=true
    rw [same]
    simp [high]
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  have listIp : (printPointerDispatch auxiliary before).ip=122 := by
    unfold printPointerDispatch
    simp only [execute,conditionHolds,sign,if_true,setIp]
    rw [testIp]
    rfl
  obtain ⟨moveAuxiliary,remaining,moveCost,tail,compatible⟩ :=
    admitted_print_list_until_cpu_head transport pointerCode .open listIp
      (excluded _ (by simpa only [pointerFrame.registers] using bounded)) pointerCompatible pointerTail
  change AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat) remaining (printCellListEntry auxiliary before) out world after events at tail
  have execution := print_cell_entry_execution code entry addressBound source auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2,execution.1,execution.2.1,compatible⟩

/-- Actual cell170 first-return refinement uses only the all-observed list
IH on its derived124 resources, actual marker40 and preserved DX. The same
remaining first-return trace is retargeted by the proved stack equality;
complete original caller/frame/heap/events are transported back to170. -/
theorem admitted_print_cell_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address reserve : Nat} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest}
    (listIH : AdmittedPrintListObservedGoal Compatible Protected context semantic names address (BitVec.ofNat 8 40)
      registers outRegisters requests reserve) :
    AdmittedPrintObjectObservedGoal Compatible Protected context semantic names (.cell address) registers outRegisters requests reserve := by
  intro before world resources entry source bounded registersSame initial count out after events observed
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current under stopped
    omega
  have addressBound : address<8192 := Nat.lt_trans bounded resources.heap.capacity
  obtain ⟨auxiliary,remaining,cost,tail,entryPost,prefixCpu,prefixBios,entryCompatible⟩ :=
    admitted_print_cell_bounded_until_entry transport resources.code entry addressBound source (Nat.le_refl _) excluded initial observed
  have prepared := print_cell_entry_resources resources entry bounded source auxiliary world
  have sameDx := prepared.2.2.2.2.2.trans (congrArg PrintRegisters.dx registersSame)
  have listObserved : AdmittedBiosUntil Protected
      (fun current => ((printCellListEntry auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printCellListEntry auxiliary before) out world after events := by
    simpa only [entryPost.registers .sp (by decide)] using tail
  obtain ⟨post,eventSound,heap,childCpu,childBios,childObserved,compatible⟩ :=
    listIH (printCellListEntry auxiliary before) world prepared.2.2.2.1 entryPost.entry
      prepared.2.2.2.2.1 bounded entryPost.marker sameDx entryCompatible remaining out after events listObserved
  exact ⟨print_cell_list_return entryPost post,eventSound,heap,bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedCellObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCellObservedCurrentDraft.admitted_print_cell_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedApplyPrintObservedPrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEqPrefixFrameDraft FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedApplyPrintPrefixCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The first actual334 TEST supplies
its real auxiliary. Seven fixed following opcodes consume the SAME parenttail.
Currentgenuine8 is used only for independentfullPost/Compatible conclusions,
never to invert a FirstReturn into an Observed trace. -/
private theorem print_builtin_fixed_head
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : BuiltinSite)
    (entry : before.ip=BitVec.ofNat 16 (builtinSiteOffset site)) (active : ¬halt before)
    (notEqual : site≠.equalTest) (notAtom : site≠.atomTest) (notFalse : site≠.falseValue)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before)
        out world after events := by
  obtain ⟨selected,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (fun selected => by
      have step := builtin_site_step code site entry selected
      rw [builtin_site_action_fixed site selected before notEqual notAtom notFalse] at step
      exact step) active run
  exact ⟨remaining,cost,tail⟩

theorem admitted_apply_print_bounded_until_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop}
    {semantic : AssemblyLisp.EvalState} {arguments first rest : Ptr}
    {before out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (word : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=8+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printBuiltinEntry auxiliary before) out world after events ∧
      PrintBuiltinEntryPost semantic before (printBuiltinEntry auxiliary before) first ∧
      ArchitectureCore.Steps 8 before (printBuiltinEntry auxiliary before) ∧
      BiosExecution 8 before (printBuiltinEntry auxiliary before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        8 before (printBuiltinEntry auxiliary before) world world [] ∧
      Compatible (printBuiltinEntry auxiliary before) world := by
  obtain ⟨auxiliary,c1,cost1,frame1,tail1⟩ := admitted_until_cpu_choices_head
    (fun selected => apply_dispatch_site_step code .test entry selected) (excluded before bounded) run
  change AdmittedBiosUntil Protected halt c1 (applyTest auxiliary before) out world after events at tail1
  have next : ∀ {a b : State}, RuntimeCodeLoaded a ∧ a.regs .sp=before.regs .sp →
      EqReadonlySpFrame a b → RuntimeCodeLoaded b ∧ b.regs .sp=before.regs .sp := by
    intro a b node frame
    exact ⟨eq_readonly_sp_code node.1 frame,frame.2.2.trans node.2⟩
  have n0 : RuntimeCodeLoaded before ∧ before.regs .sp=before.regs .sp := ⟨code,rfl⟩
  have f1 := eq_apply_test_frame auxiliary before
  have n1 := next n0 f1
  have f2 := eq_apply_branch_frame auxiliary before
  have n2 := next n1 f2
  have f3 := eq_prefix_site_frame .limit false (applyDispatch auxiliary before)
  have n3 := next n2 f3
  have namedSp3 : (builtinHeader1 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := by
    simpa only [eqPrefixBuiltinSite,builtinSiteLength,builtinHeader1] using n3.2
  have f4 := eq_prefix_site_frame .resolve false (builtinHeader1 (applyDispatch auxiliary before))
  have n4 := next n3 f4
  have namedSp4 : (builtinHeader2 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := by
    simpa only [eqPrefixBuiltinSite,builtinSiteLength,builtinHeader2] using n4.2
  have f5 := eq_prefix_site_frame .first false (builtinHeader2 (applyDispatch auxiliary before))
  have n5 := next n4 f5
  have namedSp5 : (builtinHeader3 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := by
    simpa only [eqPrefixBuiltinSite,builtinSiteLength,builtinHeader3] using n5.2
  have f6 := eq_prefix_site_frame .atomBranch false (builtinHeader3 (applyDispatch auxiliary before))
  have n6 := next n5 f6
  have namedSp6 : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := by
    simpa only [eqPrefixBuiltinSite,builtinSiteLength,builtinHeader4] using n6.2
  have f7 := eq_prefix_site_frame .printCompare false (builtinHeader4 (applyDispatch auxiliary before))
  have n7 := next n6 f7
  have namedSp7 : (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))).regs .sp=before.regs .sp := by
    simpa only [eqPrefixBuiltinSite,builtinSiteLength,carBranch1] using n7.2
  have f8 := eq_prefix_site_frame .printBranch false (carBranch1 (builtinHeader4 (applyDispatch auxiliary before)))
  have n8 := next n7 f8
  have dword := (congrFun (apply_dispatch_frame auxiliary before).registers .ax).trans word
  have hword := ((builtin_header_frame (applyDispatch auxiliary before)).registers .ax (by decide)).trans dword
  have dip := apply_atom_dispatch_ip (symbol := 28) word (by decide) entry auxiliary
  have hips := builtin_header_ips (symbol := 28) dword (by decide) dip
  have hip : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    simpa using hips.2.2.2
  have comparedIp : (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))).ip=262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute,setIp]
    rw [hip] <;> simp [byteAluData,setIp] <;> decide
  obtain ⟨branchAux,c2,cost2,frame2,tail2⟩ := admitted_until_cpu_choices_head
    (fun selected => apply_dispatch_site_step n1.1 .branch (apply_test_ip auxiliary entry) selected)
    (excluded _ (by rw [n1.2]; exact bounded)) tail1
  change AdmittedBiosUntil Protected halt c2 (applyDispatch auxiliary before) out world after events at tail2
  obtain ⟨c3,cost3,tail3⟩ := print_builtin_fixed_head n2.1 .limit (dip)
    (excluded _ (by have same : (applyDispatch auxiliary before).regs .sp=before.regs .sp := n2.2; rw [same]; exact bounded))
    (by decide) (by decide) (by decide) tail2
  change AdmittedBiosUntil Protected halt c3 (builtinHeader1 (applyDispatch auxiliary before)) out world after events at tail3
  obtain ⟨c4,cost4,tail4⟩ := print_builtin_fixed_head n3.1 .resolve (hips.1)
    (excluded _ (by change ((builtinHeader1 (applyDispatch auxiliary before)).regs .sp).toNat≤ceiling; rw [namedSp3]; exact bounded))
    (by decide) (by decide) (by decide) tail3
  change AdmittedBiosUntil Protected halt c4 (builtinHeader2 (applyDispatch auxiliary before)) out world after events at tail4
  obtain ⟨c5,cost5,tail5⟩ := print_builtin_fixed_head n4.1 .first (hips.2.1)
    (excluded _ (by change ((builtinHeader2 (applyDispatch auxiliary before)).regs .sp).toNat≤ceiling; rw [namedSp4]; exact bounded))
    (by decide) (by decide) (by decide) tail4
  change AdmittedBiosUntil Protected halt c5 (builtinHeader3 (applyDispatch auxiliary before)) out world after events at tail5
  obtain ⟨c6,cost6,tail6⟩ := print_builtin_fixed_head n5.1 .atomBranch (hips.2.2.1)
    (excluded _ (by change ((builtinHeader3 (applyDispatch auxiliary before)).regs .sp).toNat≤ceiling; rw [namedSp5]; exact bounded))
    (by decide) (by decide) (by decide) tail5
  change AdmittedBiosUntil Protected halt c6 (builtinHeader4 (applyDispatch auxiliary before)) out world after events at tail6
  obtain ⟨c7,cost7,tail7⟩ := print_builtin_fixed_head n6.1 .printCompare (hip)
    (excluded _ (by change ((builtinHeader4 (applyDispatch auxiliary before)).regs .sp).toNat≤ceiling; rw [namedSp6]; exact bounded))
    (by decide) (by decide) (by decide) tail6
  change AdmittedBiosUntil Protected halt c7 (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))) out world after events at tail7
  obtain ⟨c8,cost8,tail8⟩ := print_builtin_fixed_head n7.1 .printBranch (comparedIp)
    (excluded _ (by change ((carBranch1 (builtinHeader4 (applyDispatch auxiliary before))).regs .sp).toNat≤ceiling; rw [namedSp7]; exact bounded))
    (by decide) (by decide) (by decide) tail7
  change AdmittedBiosUntil Protected halt c8 (carBranch2 (builtinHeader4 (applyDispatch auxiliary before))) out world after events at tail8
  obtain ⟨actual,post,runtime,cpu,bios,compatible⟩ :=
    admitted_apply_print_eight_prefix transport rep cell word argumentsWord code entry auxiliary bounded initial
  exact ⟨auxiliary,c8,by omega,tail8,post,cpu,bios,actual,compatible⟩

end SectorLisp.X86.FirmwareAdmittedApplyPrintObservedPrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrintObservedPrefixCurrentDraft.admitted_apply_print_bounded_until_entry


namespace SectorLisp.X86.FirmwareAdmittedEmptyNameFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedNameBytePrefixDraft FirmwareAdmittedEmptyNameObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real byte-prefix3 plus actualRET179
construct the complete first-SP-return. Only after genuine SAME execution
exists, the original observed empty-name theorem calibrates its full post. -/
theorem admitted_print_name_empty_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {offset : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset [])
    (source : before.regs .si=BitVec.ofNat 16 offset) (initial : Compatible before world)
    (auxiliary : Bool) :
    AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      4 before (execute .ret 1 (printAtomByte auxiliary before)) world world [] ∧
    PrintNamePost context [] before (execute .ret 1 (printAtomByte auxiliary before)) world world ∧
    ArchitectureCore.Steps 4 before (execute .ret 1 (printAtomByte auxiliary before)) ∧
    BiosExecution 4 before (execute .ret 1 (printAtomByte auxiliary before)) world world [] ∧
    observeBiosEvents world []=some world ∧
    Compatible (execute .ret 1 (printAtomByte auxiliary before)) world := by
  obtain ⟨actualPrefix,prefixCode,prefixPost⟩ := admitted_name_byte_three_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat)
    world code entry direction auxiliary (Nat.le_refl _)
  have nul : before.memory (physical (before.segments .ds) (before.regs .si))=0 := by
    rw [source]
    simpa using represented.terminator
  have retIp : (printAtomByte auxiliary before).ip=179 := by
    simpa only [nul,ite_true] using prefixPost.entry
  have prefixSp : (printAtomByte auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide)
  have retStep : RuntimeCore.Step (printAtomByte auxiliary before)
      (execute .ret 1 (printAtomByte auxiliary before)) :=
    ⟨false,print_atom_site_step prefixCode .ret retIp false⟩
  have retFrame : OutsideInterpreterWriteFrame (printAtomByte auxiliary before)
      (execute .ret 1 (printAtomByte auxiliary before)) := by
    intro point protectedByte
    rfl
  have retSp : (execute .ret 1 (printAtomByte auxiliary before)).regs .sp=before.regs .sp+2 := by
    change (printAtomByte auxiliary before).regs .sp+2=before.regs .sp+2
    rw [prefixSp]
  have crossed : (before.regs .sp).toNat<((execute .ret 1 (printAtomByte auxiliary before)).regs .sp).toNat := by
    rw [retSp]
    change (before.regs .sp).toNat<((before.regs .sp).toNat+2)%65536
    omega
  have last : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 (printAtomByte auxiliary before) (execute .ret 1 (printAtomByte auxiliary before)) world world [] :=
    .cpu (by rw [prefixSp]; omega) retStep retFrame (.done crossed)
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      4 before (execute .ret 1 (printAtomByte auxiliary before)) world world [] := by
    simpa only [List.nil_append] using actualPrefix.append_until last
  obtain ⟨actualAux,cost,endpoint,eventsEmpty,post,cpu,bios,observed,compatible⟩ :=
    admitted_print_name_empty_observed_first_return (Protected := Protected)
      transport code entry direction upper rep represented source initial whole
  exact ⟨whole,post,cpu,bios,observed,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEmptyNameFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEmptyNameFirstDraft.admitted_print_name_empty_first_return


namespace SectorLisp.X86.FirmwareAdmittedTeletypeAvailabilityDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. This is an explicit independent
firmware ENVIRONMENT INPUT restricted to the actual151/AH14 video service.
It supplies only a genuine first-outer-IRET body, BIOS service, ABI and protected
bytes. It contains no interpreter return, Lisp value or rendered trace theorem.
No inhabitant, physical firmware availability or full PRINT closure is claimed. -/
structure AdmittedTeletypeAvailability (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop) : Prop where
  provide : ∀ {before : State} {world : BiosWorld},
    RuntimeCodeLoaded before → before.ip=151 → InterruptLayout before →
    before.segments .cs=0x7c0 → readByteReg before .ah=BitVec.ofNat 8 14 →
    Compatible before world → Nonempty (AdmittedTeletypeFirmwareWitness Protected before world)

/-- Original149 resources construct the real MOV before any firmware supply
is requested. Compatibility follows from that actual CPU step and frame. -/
theorem admitted_putchar_actual_request_resources
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (initial : Compatible before world) :
    Compatible (putCharRequestState before) world ∧
    RuntimeCodeLoaded (putCharRequestState before) ∧ (putCharRequestState before).ip=151 ∧
    InterruptLayout (putCharRequestState before) ∧
    (putCharRequestState before).segments .cs=0x7c0 ∧
    readByteReg (putCharRequestState before) .ah=BitVec.ofNat 8 14 := by
  have frame := put_char_request_frame before
  have outside : OutsideInterpreterWriteFrame before (putCharRequestState before) := by
    intro point beyond
    exact congrFun frame.2.2.1 point
  have compatible := transport.cpu initial
    ⟨false,RuntimeCore.runtime_operand_site code .at149 entry false⟩ outside
  have sp : (putCharRequestState before).regs .sp=before.regs .sp :=
    frame.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun frame.2.2.2.1 .ss).trans layout.ss,
      by rw [sp]; exact layout.lower,by rw [sp]; exact layout.upper⟩
  have requestIp : (putCharRequestState before).ip=151 := by
    change before.ip+2=151
    rw [entry]
    rfl
  exact ⟨compatible,code,requestIp,requestLayout,(congrFun frame.2.2.2.1 .cs).trans cs,frame.1⟩

theorem admitted_putchar_actual_request_firmware_available
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (initial : Compatible before world) :
    Nonempty (AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world) := by
  obtain ⟨compatible,requestCode,requestIp,requestLayout,requestCs,requestAh⟩ :=
    admitted_putchar_actual_request_resources transport code entry layout cs initial
  exact availability.provide requestCode requestIp requestLayout requestCs requestAh compatible

end SectorLisp.X86.FirmwareAdmittedTeletypeAvailabilityDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTeletypeAvailabilityDraft.admitted_putchar_actual_request_resources
#print axioms SectorLisp.X86.FirmwareAdmittedTeletypeAvailabilityDraft.admitted_putchar_actual_request_firmware_available


namespace SectorLisp.X86.FirmwareAdmittedServiceResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The independently constructed
admitted service supplies its actual count, world and event. Compatibility
is transported along that same actualPrefix. No interpreter stop is asserted. -/
theorem admitted_service_call_prefix_compatible
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (active : ¬halt before) (initial : Compatible before world)
    (call : AdmittedBiosCall Protected count before out world after event) :
    AdmittedBiosPrefix Protected halt count before out world after [event] ∧
      Compatible out after := by
  have actualPrefix := admitted_service_call_one_prefix active call
  exact ⟨actualPrefix,AdmittedBiosPrefix.compatible transport actualPrefix initial⟩

end SectorLisp.X86.FirmwareAdmittedServiceResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceResourceDraft.admitted_service_call_prefix_compatible


namespace SectorLisp.X86.FirmwareAdmittedServiceObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Extract admission already carried
by the actual service constructor. This never upgrades a raw execution and
requires no preservation assumption for unrelated raw firmware paths. -/
theorem admitted_service_original_layout
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event) : InterruptLayout before := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame => exact layout

theorem admitted_keyboard_call_actual_witness
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {key : BiosKey}
    (call : AdmittedBiosCall Protected count before out world after (.keyboard key)) :
    ∃ witness : AdmittedKeyboardFirmwareWitness Protected before world,
      count=witness.firmwareCount+2 ∧ out=iretData witness.exited ∧
      after=witness.after ∧ witness.key=key := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    cases vectorMatches
    refine ⟨{ image := _,firmwareCount := _,exited := _,after := _,key := key, valid := valid,body := body,service := service,abi := abi,frame := frame },rfl,rfl,rfl,rfl⟩

theorem admitted_teletype_call_actual_witness
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {request : TeletypeRequest}
    (call : AdmittedBiosCall Protected count before out world after (.teletype request)) :
    ∃ witness : AdmittedTeletypeFirmwareWitness Protected before world,
      count=witness.firmwareCount+2 ∧ out=iretData witness.exited ∧
      after=witness.after ∧ witness.request=request := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    cases vectorMatches
    refine ⟨{ image := _,firmwareCount := _,exited := _,after := _,request := request, valid := valid,body := body,service := service,abi := abi,frame := frame },rfl,rfl,rfl,rfl⟩

theorem admitted_keyboard_actual_call_post
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {key : BiosKey}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (call : AdmittedBiosCall Protected count before out world after (.keyboard key)) :
    GetTokenKeyboardPost before out key world after := by
  have layout := admitted_service_original_layout call
  obtain ⟨witness,cost,stateSame,worldSame,keySame⟩ := admitted_keyboard_call_actual_witness call
  have post := (admitted_keyboard_firmware_witness_call witness layout code entry).2
  rw [←stateSame,←worldSame,keySame] at post
  exact post

theorem admitted_teletype_actual_call_post
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {request : TeletypeRequest}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151)
    (call : AdmittedBiosCall Protected count before out world after (.teletype request)) :
    PutCharBiosPost before out request world after := by
  have layout := admitted_service_original_layout call
  obtain ⟨witness,cost,stateSame,worldSame,requestSame⟩ := admitted_teletype_call_actual_witness call
  have post := (admitted_teletype_firmware_witness_call witness layout code entry).2
  rw [←stateSame,←worldSame,requestSame] at post
  exact post

end SectorLisp.X86.FirmwareAdmittedServiceObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_service_original_layout
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_keyboard_call_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_teletype_call_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_keyboard_actual_call_post
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_teletype_actual_call_post


namespace SectorLisp.X86.FirmwareAdmittedCellFirstCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedNameBytePrefixDraft FirmwareAdmittedPrintGoalsDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. GenuineTEST170/JS172/MOV122
actualPrefix reaches124 fromencodedboundedcell, then the originaluniformListFirstIH
constructsactualcallerUntil. No successful childtrace orRawInverse is supplied. -/
theorem admitted_print_cell_original_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address reserve : Nat} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (listIH : AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address
      (BitVec.ofNat 8 40) registers outRegisters requests reserve) :
    AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names (.cell address)
      registers outRegisters requests reserve := by
  intro before world resources entry source bounded registersSame initial
  have addressBound : address<8192 := Nat.lt_trans bounded resources.heap.capacity
  obtain ⟨first,testCode,testSp⟩ := admitted_name_cpu_one_prefix (Protected := Protected)
    (ceiling := (before.regs .sp).toNat) world resources.code .pointerTest entry
    (by decide) (by decide) false (Nat.le_refl _)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 before (printPointerTest false before) world world [] at first
  change RuntimeCodeLoaded (printPointerTest false before) at testCode
  change (printPointerTest false before).regs .sp=before.regs .sp at testSp
  have testIp : (printPointerTest false before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  obtain ⟨second,pointerCode,pointerSp⟩ := admitted_name_cpu_one_prefix (Protected := Protected)
    (ceiling := (before.regs .sp).toNat) world testCode .listBranch testIp (by decide) (by decide) false
    (by rw [testSp]; exact Nat.le_refl _)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 (printPointerTest false before) (printPointerDispatch false before) world world [] at second
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  have high : 32768≤(before.regs .si).toNat := by
    rw [source]
    change 32768≤(encodeCell address).toNat
    rw [encodeCell_toNat addressBound]
    omega
  have sign : (printPointerTest false before).flags.sign=true := by
    change decide (32768≤(before.regs .si &&& before.regs .si).toNat)=true
    rw [same]
    simp [high]
  have listIp : (printPointerDispatch false before).ip=122 := by
    unfold printPointerDispatch
    simp only [execute,conditionHolds,sign,if_true,setIp]
    rw [testIp]
    rfl
  have pointer := print_pointer_dispatch_execution resources.code entry false world
  have pointerBound : ((printPointerDispatch false before).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [pointer.2.2.registers]
    exact Nat.le_refl _
  have lastFrame : OutsideInterpreterWriteFrame (printPointerDispatch false before)
      (printCellListEntry false before) := by
    intro point protection
    rfl
  have third : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 (printPointerDispatch false before) (printCellListEntry false before) world world [] :=
    .cpu (by omega) ⟨false,print_list_site_step pointer.2.1 .open listIp false⟩ lastFrame (.zero _ _)
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      3 before (printCellListEntry false before) world world [] := by
    simpa only [List.nil_append] using (first.append_prefix second).append_prefix third
  obtain ⟨cpu,bios,post,childResources,childSource,childDx⟩ :=
    print_cell_entry_resources resources entry bounded source false world
  have sameDx := childDx.trans (congrArg PrintRegisters.dx registersSame)
  obtain ⟨childCount,out,after,childUntil,childPost,childHeap,childCpu,childBios,childObserved,compatible⟩ :=
    listIH (printCellListEntry false before) world childResources post.entry childSource bounded post.marker sameDx
      (actualPrefix.compatible transport initial)
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      childCount (printCellListEntry false before) out world after (requests.map BiosEvent.teletype) := by
    simpa only [post.registers .sp (by decide)] using childUntil
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (3+childCount) before out world after (requests.map BiosEvent.teletype) := by
    simpa only [List.nil_append] using actualPrefix.append_until parentTail
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨3+childCount,out,after,whole,print_cell_list_return post childPost,childHeap,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCellFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCellFirstCurrentDraft.admitted_print_cell_original_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedListPreludeObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedListPreludeFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. ActualSAME124 trace is consumed at
three fixed realCPU edges. No genuineFirst actualPrefix is inverted intoObserved. -/
theorem admitted_print_list_head_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    {heap : Heap} {next address : Nat} {car cdr : Ptr}
    (rep : MachineHeap before heap next) (cell : heap address=some (car,cdr))
    (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (printListHeadCall before) out world after events ∧
      RuntimeCodeLoaded (printListHeadCall before) ∧ MachineHeap (printListHeadCall before) heap next ∧
      (printListHeadCall before).ip=167 ∧ (printListHeadCall before).regs .si=encodePtr car ∧
      loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr ∧
      loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 ∧
      ((printListHeadCall before).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
      Compatible (printListHeadCall before) world := by
  have pushLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushCode : RuntimeCodeLoaded (printListSaveTail before) :=
    push_runtime_loaded code pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushIp : (printListSaveTail before).ip=126 := by
    change before.ip+2=126
    rw [entry]
    rfl
  have loadCode : RuntimeCodeLoaded (printListLoadHead before) := pushCode
  have loadIp : (printListLoadHead before).ip=128 := by
    change (printListSaveTail before).ip+2=128
    rw [pushIp]
    rfl
  have pushSp : (printListSaveTail before).regs .sp=before.regs .sp-2 := rfl
  have loadSp : (printListLoadHead before).regs .sp=(printListSaveTail before).regs .sp := rfl
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  have pushNat : ((printListSaveTail before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [pushSp,two,word_decrement_toNat _ 2 (by omega)]
  obtain ⟨pushAux,pushCount,pushCost,pushFrame,pushTail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step code .saveTail entry auxiliary) (by omega) observed
  obtain ⟨loadAux,loadCount,loadCost,loadFrame,loadTail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step pushCode .head pushIp auxiliary)
    (by rw [pushNat]; omega) pushTail
  obtain ⟨callAux,remaining,callCost,callFrame,tail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step loadCode .callHead loadIp auxiliary)
    (by rw [loadSp,pushNat]; omega) loadTail
  have c0 := transport.cpu initial ⟨pushAux,print_list_site_step code .saveTail entry pushAux⟩ pushFrame
  have c1 := transport.cpu c0 ⟨loadAux,print_list_site_step pushCode .head pushIp loadAux⟩ loadFrame
  have c2 := transport.cpu c1 ⟨callAux,print_list_site_step loadCode .callHead loadIp callAux⟩ callFrame
  obtain ⟨actualPrefix,cpu,bios,outputCode,outputHeap,target,head,savedTail,savedReturn,outputNat⟩ :=
    admitted_print_list_head_three_prefix (Protected := Protected) world rep cell code entry cs ss lower upper source bx bounded
  exact ⟨remaining,by omega,tail,outputCode,outputHeap,target,head,savedTail,savedReturn,outputNat,c2⟩

end SectorLisp.X86.FirmwareAdmittedListPreludeObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListPreludeObservedCurrentDraft.admitted_print_list_head_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedPrintArgumentsDispatchDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual providers: CPUChoices81,
PrintArgumentsDispatch61, PrintArgumentsSites and PrintArgumentsDispatch.
The actual TEST auxiliary is extracted from the same admitted trace. -/
theorem admitted_print_arguments_site_until_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PrintArgumentsSite)
    (entry : before.ip=BitVec.ofNat 16 (printArgumentsSiteOffset site)) (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before)
        out world after events := by
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (fun selected => print_arguments_site_step code site entry selected) active run
  exact ⟨auxiliary,remaining,cost,tail⟩

theorem admitted_print_arguments_bounded_until_dispatch {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printArgumentsBranch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printArgumentsBranch auxiliary before) ∧
      PrintArgumentsControlPost before (printArgumentsBranch auxiliary before) ∧
      (printArgumentsBranch auxiliary before).ip=(if before.regs .si=0 then 165 else 170) ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        3 before (printArgumentsBranch auxiliary before) world world [] ∧
      Compatible (printArgumentsBranch auxiliary before) world := by
  obtain ⟨exchangeAuxiliary,exchangeCount,exchangeCost,exchangeTail⟩ :=
    admitted_print_arguments_site_until_head code .exchange entry (excluded _ bounded) observed
  change AdmittedBiosUntil Protected halt exchangeCount (printArgumentsExchange before) out world after events at exchangeTail
  have exchangeCode : RuntimeCodeLoaded (printArgumentsExchange before) := code
  have exchangeIp : (printArgumentsExchange before).ip=161 := by
    change before.ip+2=161
    rw [entry]
    rfl
  have exchangeSp : (printArgumentsExchange before).regs .sp=before.regs .sp := rfl
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    admitted_print_arguments_site_until_head exchangeCode .testMarker exchangeIp
      (excluded _ (by simpa only [exchangeSp] using bounded)) exchangeTail
  change AdmittedBiosUntil Protected halt testCount (printArgumentsTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printArgumentsTest auxiliary before) := code
  have testIp : (printArgumentsTest auxiliary before).ip=163 := by
    change (printArgumentsExchange before).ip+2=163
    rw [exchangeIp]
    rfl
  have testSp : (printArgumentsTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    admitted_print_arguments_site_until_head testCode .branch testIp
      (excluded _ (by simpa only [testSp] using bounded)) testTail
  change AdmittedBiosUntil Protected halt remaining (printArgumentsBranch auxiliary before) out world after events at tail
  obtain ⟨genuine,post,loaded,target,compatible⟩ :=
    admitted_print_arguments_dispatch_three_prefix transport code entry auxiliary bounded initial
  exact ⟨auxiliary,remaining,by omega,tail,loaded,post,target,genuine,compatible⟩


end SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedDraft.admitted_print_arguments_site_until_head
#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedDraft.admitted_print_arguments_bounded_until_dispatch


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsDispatchDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact current sources are printer
auxiliary goals72 and genuine159 dispatch61. The uniform full semantic object
IH is applied to derived resources, not replaced by a machine endpoint. -/
theorem admitted_print_arguments_nonempty_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} {before : State} {world : BiosWorld}
    (objectIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names
      pointer registers outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (nonzero : before.regs .si≠0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (auxiliary : Bool) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after (requests.map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      observeBiosEvents world (requests.map BiosEvent.teletype)=some after ∧ Compatible out after := by
  obtain ⟨genuine,control,loaded,target,compatible⟩ :=
    admitted_print_arguments_dispatch_three_prefix transport resources.code entry auxiliary
      (Nat.le_refl _) initial
  have prepared := print_arguments_dispatch_resources resources entry auxiliary world
  have objectEntry : (printArgumentsBranch auxiliary before).ip=170 := by
    simpa only [if_neg nonzero] using target
  obtain ⟨count,out,after,objectActual,post,heap,cpu,bios,observation,finalCompatible⟩ :=
    objectIH (printArgumentsBranch auxiliary before) world prepared.1 objectEntry
      (control.source.trans source) bound (prepared.2.trans pair) compatible
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count (printArgumentsBranch auxiliary before) out world after (requests.map BiosEvent.teletype) := by
    simpa only [control.registers .sp (by decide) (by decide)] using objectActual
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (3+count) before out world after (requests.map BiosEvent.teletype) := by
    simpa only [List.nil_append] using genuine.append_until parentTail
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨3+count,out,after,whole,print_arguments_dispatch_return control post,heap,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,finalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyFirstDraft.admitted_print_arguments_nonempty_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintArgumentsDispatchDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The original zero marker selects
MOV AL13 at165 after the real three-edge dispatch. All four CPU frames are
intrinsic; CR firmware starts only at the following CALL167. -/
theorem admitted_print_arguments_cr_entry_four_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159) (zero : before.regs .si=0)
    (auxiliary : Bool) (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 before (printArgumentsCrEntry auxiliary before) world world [] ∧
    PrintArgumentsCrEntryPost before (printArgumentsCrEntry auxiliary before) ∧
    Compatible (printArgumentsCrEntry auxiliary before) world := by
  obtain ⟨dispatch,control,loaded,target,compatible⟩ :=
    admitted_print_arguments_dispatch_three_prefix transport code entry auxiliary bounded initial
  have crEntry : (printArgumentsBranch auxiliary before).ip=165 := by
    simpa only [if_pos zero] using target
  have stack := control.registers .sp (by decide) (by decide)
  have frame : OutsideInterpreterWriteFrame (printArgumentsBranch auxiliary before)
      (printArgumentsCrEntry auxiliary before) := by
    intro point outside
    rfl
  have moved : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      1 (printArgumentsBranch auxiliary before) (printArgumentsCrEntry auxiliary before) world world [] :=
    .cpu (by rw [stack]; omega)
      ⟨false,print_arguments_site_step loaded .cr crEntry false⟩ frame (.zero _ _)
  have actual : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 before (printArgumentsCrEntry auxiliary before) world world [] := by
    simpa only [List.nil_append] using dispatch.append_prefix moved
  exact ⟨actual,(print_arguments_cr_entry_execution code entry zero auxiliary world).2.2,
    actual.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrEntryDraft.admitted_print_arguments_cr_entry_four_prefix


namespace SectorLisp.X86.FirmwareAdmittedListPreludeObservedGenericDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedListPreludeFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. ActualSAME124 trace is consumed at
three fixed realCPU edges. No genuineFirst actualPrefix is inverted intoObserved. -/
theorem admitted_print_list_head_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {before out : State} {world after : BiosWorld} {count ceiling : Nat} {events : List BiosEvent}
    {heap : Heap} {next address : Nat} {car cdr : Ptr}
    (rep : MachineHeap before heap next) (cell : heap address=some (car,cdr))
    (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected halt
        remaining (printListHeadCall before) out world after events ∧
      RuntimeCodeLoaded (printListHeadCall before) ∧ MachineHeap (printListHeadCall before) heap next ∧
      (printListHeadCall before).ip=167 ∧ (printListHeadCall before).regs .si=encodePtr car ∧
      loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr ∧
      loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 ∧
      ((printListHeadCall before).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
      Compatible (printListHeadCall before) world := by
  have pushLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushCode : RuntimeCodeLoaded (printListSaveTail before) :=
    push_runtime_loaded code pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushIp : (printListSaveTail before).ip=126 := by
    change before.ip+2=126
    rw [entry]
    rfl
  have loadCode : RuntimeCodeLoaded (printListLoadHead before) := pushCode
  have loadIp : (printListLoadHead before).ip=128 := by
    change (printListSaveTail before).ip+2=128
    rw [pushIp]
    rfl
  have pushSp : (printListSaveTail before).regs .sp=before.regs .sp-2 := rfl
  have loadSp : (printListLoadHead before).regs .sp=(printListSaveTail before).regs .sp := rfl
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  have pushNat : ((printListSaveTail before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [pushSp,two,word_decrement_toNat _ 2 (by omega)]
  obtain ⟨pushAux,pushCount,pushCost,pushFrame,pushTail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step code .saveTail entry auxiliary) (excluded before bounded) observed
  obtain ⟨loadAux,loadCount,loadCost,loadFrame,loadTail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step pushCode .head pushIp auxiliary)
    (excluded _ (by rw [pushNat]; omega)) pushTail
  obtain ⟨callAux,remaining,callCost,callFrame,tail⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => print_list_site_step loadCode .callHead loadIp auxiliary)
    (excluded _ (by rw [loadSp,pushNat]; omega)) loadTail
  have c0 := transport.cpu initial ⟨pushAux,print_list_site_step code .saveTail entry pushAux⟩ pushFrame
  have c1 := transport.cpu c0 ⟨loadAux,print_list_site_step pushCode .head pushIp loadAux⟩ loadFrame
  have c2 := transport.cpu c1 ⟨callAux,print_list_site_step loadCode .callHead loadIp callAux⟩ callFrame
  obtain ⟨actualPrefix,cpu,bios,outputCode,outputHeap,target,head,savedTail,savedReturn,outputNat⟩ :=
    admitted_print_list_head_three_prefix (Protected := Protected) world rep cell code entry cs ss lower upper source bx bounded
  exact ⟨remaining,by omega,tail,outputCode,outputHeap,target,head,savedTail,savedReturn,outputNat,c2⟩

end SectorLisp.X86.FirmwareAdmittedListPreludeObservedGenericDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListPreludeObservedGenericDraft.admitted_print_list_head_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedPutCharRequestServiceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedServiceResourceDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real MOV AH149 and the independent
first-outer-IRET witness construct the actual request/service parent actualPrefix.
The actualPrefix endpoint is the service return153, not a procedure stopping claim.
The host must supply current95 and safe23 with the real PutCharEntry provider. -/
theorem admitted_putchar_request_service_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (bounded : (before.regs .sp).toNat≤ceiling)
    (initial : Compatible before world)
    (witness : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      (1+(witness.firmwareCount+2)) before (iretData witness.exited)
      world witness.after [.teletype witness.request] ∧
    PutCharBiosPost (putCharRequestState before) (iretData witness.exited)
      witness.request world witness.after ∧ Compatible (iretData witness.exited) witness.after := by
  have frame := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    frame.2.2.2.2.2 .sp (by decide)
  have requestSegments : (putCharRequestState before).segments=before.segments := frame.2.2.2.1
  have active : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have step : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨false,RuntimeCore.runtime_operand_site code .at149 entry false⟩
  have outside : OutsideInterpreterWriteFrame before (putCharRequestState before) := by
    intro point beyond
    exact congrFun frame.2.2.1 point
  have requestPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      1 before (putCharRequestState before) world world [] :=
    .cpu active step outside (.zero _ _)
  have requestCompatible := AdmittedBiosPrefix.compatible transport requestPrefix initial
  have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
  have requestIp : (putCharRequestState before).ip=151 := by
    change before.ip+2=151
    rw [entry]
    rfl
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun requestSegments .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  obtain ⟨call,post⟩ := admitted_teletype_firmware_witness_call witness requestLayout requestCode requestIp
  obtain ⟨servicePrefix,compatible⟩ := admitted_service_call_prefix_compatible
    (halt := fun current => ceiling<(current.regs .sp).toNat) transport
    (by rw [requestSp]; exact active) requestCompatible call
  have whole : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      (1+(witness.firmwareCount+2)) before (iretData witness.exited)
      world witness.after [.teletype witness.request] := by
    simpa only [List.nil_append] using requestPrefix.append_prefix servicePrefix
  exact ⟨whole,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPutCharRequestServiceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPutCharRequestServiceDraft.admitted_putchar_request_service_prefix


namespace SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedInterruptHeadDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedServiceObservedDraft FirmwareAdmittedServiceResourceDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original admitted interrupt heads
supply their actual firmware witnesses, counts, events, ABI and SAME suffix.
No global preservation contract for unrelated raw BIOS paths is required. -/
theorem admitted_teletype_until_actual_witness
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151)
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (witness : AdmittedTeletypeFirmwareWitness Protected before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.teletype witness.request::tailEvents ∧
      AdmittedBiosUntil Protected halt remaining (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost before (iretData witness.exited) witness.request world witness.after ∧
      Compatible (iretData witness.exited) witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,cost,eventOrder,call,matchingEvent,tail⟩ :=
    admitted_until_interrupt_service_head decoded active run
  cases event with
  | keyboard key =>
    have different : BitVec.ofNat 8 16≠BitVec.ofNat 8 22 := by decide
    exact False.elim (different matchingEvent)
  | teletype request =>
    obtain ⟨witness,witnessCost,witnessState,witnessWorld,witnessPayload⟩ :=
      admitted_teletype_call_actual_witness call
    have post := admitted_teletype_actual_call_post code entry call
    obtain ⟨servicePrefix,compatible⟩ := admitted_service_call_prefix_compatible
      (halt := halt) transport active initial call
    rw [witnessCost] at cost
    rw [←witnessPayload] at eventOrder post
    rw [witnessState,witnessWorld] at tail compatible post
    exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩

theorem admitted_keyboard_until_actual_witness
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (witness : AdmittedKeyboardFirmwareWitness Protected before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.keyboard witness.key::tailEvents ∧
      AdmittedBiosUntil Protected halt remaining (iretData witness.exited) out witness.after after tailEvents ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after ∧
      Compatible (iretData witness.exited) witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,cost,eventOrder,call,matchingEvent,tail⟩ :=
    admitted_until_interrupt_service_head decoded active run
  cases event with
  | teletype request =>
    have different : BitVec.ofNat 8 22≠BitVec.ofNat 8 16 := by decide
    exact False.elim (different matchingEvent)
  | keyboard key =>
    obtain ⟨witness,witnessCost,witnessState,witnessWorld,witnessPayload⟩ :=
      admitted_keyboard_call_actual_witness call
    have post := admitted_keyboard_actual_call_post code entry call
    obtain ⟨servicePrefix,compatible⟩ := admitted_service_call_prefix_compatible
      (halt := halt) transport active initial call
    rw [witnessCost] at cost
    rw [←witnessPayload] at eventOrder post
    rw [witnessState,witnessWorld] at tail compatible post
    exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft.admitted_teletype_until_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft.admitted_keyboard_until_actual_witness


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original159 observation is cut into
its actual CPU dispatch and the same object trace. The uniform observed object
IH retains all initial resources and arbitrary final count/world/events. -/
theorem admitted_print_arguments_nonempty_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (objectIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names
      pointer registers outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (nonzero : before.regs .si≠0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
    events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
    observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,remaining,cost,tail,loaded,control,target,genuine,compatible⟩ :=
    admitted_print_arguments_bounded_until_dispatch transport resources.code entry
      (Nat.le_refl _) excluded initial observed
  have prepared := print_arguments_dispatch_resources resources entry auxiliary world
  have objectEntry : (printArgumentsBranch auxiliary before).ip=170 := by
    simpa only [if_neg nonzero] using target
  have objectObserved : AdmittedBiosUntil Protected
      (fun current => ((printArgumentsBranch auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printArgumentsBranch auxiliary before) out world after events := by
    simpa only [control.registers .sp (by decide) (by decide)] using tail
  obtain ⟨post,eventSound,heap,cpu,bios,observation,finalCompatible⟩ :=
    objectIH (printArgumentsBranch auxiliary before) world prepared.1 objectEntry
      (control.source.trans source) bound (prepared.2.trans pair) compatible
      remaining out after events objectObserved
  exact ⟨print_arguments_dispatch_return control post,eventSound,heap,
    bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),finalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsNonemptyObservedDraft.admitted_print_arguments_nonempty_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintArgumentsObservedDraft FirmwareAdmittedPrintArgumentsCrEntryDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Providers: actual159 Observed70
and genuineCRentry40. The actual same trace selects165 and supplies its MOV
edge; the returned SAME suffix, count, world and events are unchanged. -/
theorem admitted_print_arguments_bounded_until_cr_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {ceiling count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159) (zero : before.regs .si=0)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printArgumentsCrEntry auxiliary before) out world after events ∧
      PrintArgumentsCrEntryPost before (printArgumentsCrEntry auxiliary before) ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        4 before (printArgumentsCrEntry auxiliary before) world world [] ∧
      Compatible (printArgumentsCrEntry auxiliary before) world := by
  obtain ⟨auxiliary,branchCount,branchCost,branchTail,branchCode,branchPost,branchTarget,branchPrefix,branchCompatible⟩ :=
    admitted_print_arguments_bounded_until_dispatch transport code entry bounded excluded initial observed
  have crIp : (printArgumentsBranch auxiliary before).ip=165 := by
    simpa only [if_pos zero] using branchTarget
  obtain ⟨moveAuxiliary,remaining,moveCost,tail⟩ :=
    admitted_print_arguments_site_until_head branchCode .cr crIp
      (excluded _ (by simpa only [branchPost.registers .sp (by decide) (by decide)] using bounded)) branchTail
  change AdmittedBiosUntil Protected halt remaining (printArgumentsCrEntry auxiliary before) out world after events at tail
  obtain ⟨genuine,post,compatible⟩ :=
    admitted_print_arguments_cr_entry_four_prefix transport code entry zero auxiliary bounded initial
  exact ⟨auxiliary,remaining,by omega,tail,post,genuine,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedEntryDraft.admitted_print_arguments_bounded_until_cr_entry


namespace SectorLisp.X86.FirmwareAdmittedConcreteTeletypeAvailabilityDraft

open ContextualFirmwareDesignDraft FirmwareCompatibleInstanceDraft FirmwareConcretePrintEntryDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedTeletypeAvailabilityDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. This is ONE explicit model instance
of restricted151 availability: the original five-byte IVT/IRET profile and
annotated teletype service. It preserves the broad conditional theorem and
does not claim physical BIOS behavior, keyboard availability or final binary
refinement. The actual first-outer-IRET body is constructed directly. -/
theorem concrete_profile_teletype_availability :
    AdmittedTeletypeAvailability PrintCompatible PrintProtected := by
  refine ⟨?_⟩
  intro before world code entry layout cs function compatible
  let image := encodeFlags before.flags
  let entered := interruptData before (BitVec.ofNat 8 16) 2 image
  have valid : FlagsImage before.flags image := flags_encode_decode before.flags
  have body : FirstIretFirmwareBody 0 entered entered :=
    compatible_outer_zero_body layout compatible image
  have saved : loadWord entered .ss (entered.regs .sp+4)=image := by
    rw [show (4 : Word)=BitVec.ofNat 16 4 from by decide]
    exact (interrupt_saved_words layout (BitVec.ofNat 8 16) 2 image).2.2
  have abi : PutCharFirmwareFrame before entered image := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    · intro reg apart
      rfl
    · intro segment apart
      change (if segment=.cs then _ else before.segments segment)=before.segments segment
      rw [if_neg apart]
    · rw [saved]
      exact congrArg (fun f : Flags => f.direction) valid
    · rw [saved]
      exact congrArg (fun f : Flags => f.interrupt) valid
    · rw [saved]
      exact congrArg (fun f : Flags => f.trap) valid
    · intro point protectedByte
      rfl
  have serviceFunction : readByteReg entered .ah=BitVec.ofNat 8 14 := by
    change readByteReg before .ah=BitVec.ofNat 8 14
    exact function
  have frame : FirmwareByteFrame PrintProtected before (iretData entered) :=
    compatible_interrupt_iret_protected_frame layout image
  exact ⟨{image:=image,firmwareCount:=0,exited:=entered, after:={world with teletype:=world.teletype++[teletypeRequest entered]}, request:=teletypeRequest entered,valid:=valid,body:=body, service:=BiosService.teletype world serviceFunction,abi:=abi,frame:=frame}⟩

/-- The compatible-entry side of this particular model is also nonempty.
This reuses the original fixed-image concrete state, not a fabricated successful
printer endpoint. No Reader or full eight-goal result follows from it. -/
theorem concrete_profile_has_original_print_entry (world : BiosWorld) :
    ∃ before, RuntimeCodeLoaded before ∧ before.ip=149 ∧
      before.segments .cs=0x7c0 ∧ before.segments .ss=0x7c0 ∧
      518≤(before.regs .sp).toNat ∧ (before.regs .sp).toNat+1<32768 ∧
      PrintCompatible before world := by
  obtain ⟨code,entry,cs,ss,lower,upper⟩ := concrete_print_entry
  exact ⟨concreteState,code,entry,cs,ss,lower,upper,concrete_print_compatible world⟩

end SectorLisp.X86.FirmwareAdmittedConcreteTeletypeAvailabilityDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConcreteTeletypeAvailabilityDraft.concrete_profile_teletype_availability
#print axioms SectorLisp.X86.FirmwareAdmittedConcreteTeletypeAvailabilityDraft.concrete_profile_has_original_print_entry


namespace SectorLisp.X86.FirmwareAdmittedNonCrCharacterDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTransportDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedPutCharRequestServiceDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host must include current95, safe23,
request14958, real PrintCharacterBios, PutCharTraceHeads and PrefixAppend.
The independent first-outer-IRET witness supplies only a real firmware body,
service and ABI. Every caller CPU edge and its outside frame is constructed.
No global firmware environment, observed-success premise or endpoint oracle. -/

private theorem char_cpu_memory (site : PutCharSite) (auxiliary : Bool) (st : State) :
    (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st).memory=st.memory ∧
    (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st).segments=st.segments := by
  have keepIp (target : Word) : (setIp st target).memory=st.memory ∧
      (setIp st target).segments=st.segments := ⟨rfl,rfl⟩
  cases site <;> first
    | exact ⟨rfl,rfl⟩
    | (simp only [putCharSiteInstruction,putCharSiteLength,RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute]
       split <;> exact keepIp _)

private theorem char_cpu_sp (site : PutCharSite) (auxiliary : Bool) (st : State)
    (notReturn : site ≠ .returned) :
    (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st).regs .sp=st.regs .sp := by
  cases site <;> first
    | rfl
    | contradiction
    | (simp only [putCharSiteInstruction,putCharSiteLength,RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute]
       split <;> rfl)

private theorem char_cpu_runtime {st : State} (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st) := by
  have decoded := put_char_trace_decode code site entry
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

private theorem char_cpu_prefix {Protected : Address → Prop} {st : State} {ceiling : Nat} (world : BiosWorld)
    (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (notReturn : site ≠ .returned) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      1 st (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) world world [] ∧
    RuntimeCodeLoaded (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) ∧
    (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st).regs .sp=st.regs .sp := by
  have frame := char_cpu_memory site false st
  have outside : OutsideInterpreterWriteFrame st
      (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) := by
    intro point outside
    exact congrFun frame.1 point
  have loaded : RuntimeCodeLoaded
      (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) := by
    intro index inside
    simpa only [frame.1,frame.2] using code index inside
  exact ⟨.cpu (by omega) (char_cpu_runtime code site entry false) outside (.zero _ _),
    loaded,char_cpu_sp site false st notReturn⟩

private theorem char_dispatch_two_prefix {Protected : Address → Prop} {st : State} {ceiling : Nat} (world : BiosWorld)
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 st (putCharDispatch st) world world [] ∧
    RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) := by
  have compareIp : (putCharCompare st).ip=155 := by
    change st.ip+2=155
    rw [entry]
    rfl
  obtain ⟨first,code1,sp1⟩ := char_cpu_prefix world code .compare entry (by decide) bounded
  change AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
    1 st (putCharCompare st) world world [] at first
  obtain ⟨second,code2,sp2⟩ := char_cpu_prefix world code1 .branch compareIp (by decide)
    (by simpa only [sp1] using bounded)
  change AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
    1 (putCharCompare st) (putCharDispatch st) world world [] at second
  have combined := first.append_prefix second
  have original := put_char_dispatch_execution code entry world
  exact ⟨by simpa only [List.nil_append] using combined,original.2.2.1,original.2.2.2.1⟩

/-- The actual non-CR suffix has four CPU edges and stops only after RET. -/
private theorem char_noncr_four_until {Protected : Address → Prop} {st : State} (world : BiosWorld)
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (notCr : readByteReg st .al ≠ BitVec.ofNat 8 13) (upper : (st.regs .sp).toNat+1<32768) :
    AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      4 st (putCharReturn st) world world [] := by
  obtain ⟨dispatch,dispatchCode,dispatchPost⟩ := char_dispatch_two_prefix (ceiling := (st.regs .sp).toNat) world code entry (Nat.le_refl _)
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using dispatchPost.entry
  obtain ⟨exchange,exchangeCode,exchangeSp⟩ := char_cpu_prefix (ceiling := (st.regs .sp).toNat) world dispatchCode .exchange exchangeIp (by decide)
    (by rw [dispatchPost.registers]; exact Nat.le_refl _)
  change AdmittedBiosPrefix Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
    1 (putCharDispatch st) (putCharExchange st) world world [] at exchange
  have retIp : (putCharExchange st).ip=158 := by
    change (putCharDispatch st).ip+1=158
    rw [exchangeIp]
    rfl
  have retMemory := char_cpu_memory .returned false (putCharExchange st)
  have retOutside : OutsideInterpreterWriteFrame (putCharExchange st) (putCharReturn st) := by
    intro point outside
    exact congrFun retMemory.1 point
  have execution := put_char_return_execution code entry notCr world
  have retPost := execution.2.2.2.1
  have crossed : (st.regs .sp).toNat<((putCharReturn st).regs .sp).toNat := by
    rw [retPost.stack]
    change (st.regs .sp).toNat<((st.regs .sp).toNat+2)%65536
    omega
  have exchangeSpOriginal : (putCharExchange st).regs .sp=(putCharDispatch st).regs .sp := exchangeSp
  have retActive : ¬(st.regs .sp).toNat<((putCharExchange st).regs .sp).toNat := by
    rw [exchangeSpOriginal,dispatchPost.registers]
    omega
  have last : AdmittedBiosUntil Protected
      (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      1 (putCharExchange st) (putCharReturn st) world world [] :=
    .cpu retActive (char_cpu_runtime exchangeCode .returned retIp false) retOutside (.done crossed)
  simpa only [List.nil_append] using (dispatch.append_prefix exchange).append_until last

/- One canonical two-edge service follows the real MOV149. -/
/-- MOV149, actual INT/body/IRET, then CMP153/JE155/XCHG157/RET158.
The fixed count is the supplied actual body count plus seven real edges. -/
theorem admitted_print_character_noncr_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
    (initial : Compatible before world)
    (witness : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world) :
    AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
      world witness.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
    PrintCharacterPost context before (putCharReturn (iretData witness.exited)) world witness.after ∧
    ArchitectureCore.Steps (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited)) ∧
    BiosExecution (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
      world witness.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
    observeBiosEvents world ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)=some witness.after ∧
    Compatible (putCharReturn (iretData witness.exited)) witness.after := by
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  obtain ⟨actualPrefix,biosPost,serviceCompatible⟩ :=
    admitted_putchar_request_service_prefix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) transport code entry layout (Nat.le_refl _) initial witness
  have serviceCode := put_char_bios_code requestLayout biosPost
    (show RuntimeCodeLoaded (putCharRequestState before) from code)
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceSp : (iretData witness.exited).regs .sp=before.regs .sp :=
    biosPost.stack.trans requestSp
  have serviceNotCr : readByteReg (iretData witness.exited) .al ≠ BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact notCr
  have serviceUpper : ((iretData witness.exited).regs .sp).toNat+1<32768 := by
    rw [serviceSp]
    exact layout.upper
  have tail := char_noncr_four_until (Protected := Protected) witness.after
    serviceCode biosPost.entry serviceNotCr serviceUpper
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      4 (iretData witness.exited) (putCharReturn (iretData witness.exited))
      witness.after witness.after [] := by
    simpa only [serviceSp] using tail
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
      world witness.after [.teletype witness.request] := by
    simpa only [List.append_nil,show 1+(witness.firmwareCount+2)+4=witness.firmwareCount+7 from by omega]
      using actualPrefix.append_until parentTail
  -- Only after genuine admission exists, the independent raw witness is used
  -- in the original full-post theorem; no raw trace is lifted into admission.
  let rawWitness := witness.toRawWitness
  have original := put_char_single_execution code entry cs requestLayout notCr
    rawWitness.valid rawWitness.firmware rawWitness.returned rawWitness.service rawWitness.abi
  have post := print_character_single_post rep notCr original.2.2
  dsimp only [rawWitness,AdmittedTeletypeFirmwareWitness.toRawWitness] at post
  have requestSame : witness.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    have request := biosPost.request.trans moved.2.1
    simpa only [teletypeRequest,rep.page,rep.color] using request
  have eventsSame : [.teletype witness.request]=
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simp only [characterRequests,if_neg notCr,List.map_cons,List.map_nil,requestSame]
  rw [eventsSame] at whole
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨whole,post,bios_until_steps (admitted_until_erases whole),raw,
    bios_execution_observed raw,admitted_until_compatible_new transport whole initial⟩

end SectorLisp.X86.FirmwareAdmittedNonCrCharacterDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNonCrCharacterDraft.admitted_print_character_noncr_first_return


namespace SectorLisp.X86.FirmwareAdmittedCrCharacterDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTransportDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedPutCharRequestServiceDraft FirmwareAdmittedNonCrCharacterDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Include current95/safe23/request58/
nonCR185 and actual PutCharCr, PutLf, PutCharTraceHeads, PrefixAppend providers.
CR takes JE155 to147, then XOR AL,7 of length2 naturally reaches149; no JMP.
The two independent first-outer-IRET witnesses refer to consecutive real worlds. -/

private theorem cr_site_step {st : State} (code : RuntimeCodeLoaded st)
    (site : PutCharSite) (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (auxiliary : Bool) : RuntimeCore.Step st
      (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st) :=
  ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code site entry]⟩

/-- Exactly CMP153, JE155 taken to147, and arbitrary-AF XOR147. -/
theorem admitted_cr_dispatch_xor_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld) (auxiliary : Bool)
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (putLfState auxiliary (putCharDispatch st)) world world [] ∧
    RuntimeCodeLoaded (putLfState auxiliary (putCharDispatch st)) ∧
    (putLfState auxiliary (putCharDispatch st)).ip=149 ∧
    readByteReg (putLfState auxiliary (putCharDispatch st)) .al=BitVec.ofNat 8 10 ∧
    (putLfState auxiliary (putCharDispatch st)).regs .sp=st.regs .sp ∧
    (putLfState auxiliary (putCharDispatch st)).segments=st.segments := by
  have dispatch := put_char_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have compareIp : (putCharCompare st).ip=155 := by
    change st.ip+2=155
    rw [entry]
    rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareSp : (putCharCompare st).regs .sp=st.regs .sp := rfl
  have compareMemory : (putCharCompare st).memory=st.memory := rfl
  have lfIp : (putCharDispatch st).ip=147 := by
    simpa only [if_pos cr] using frame.entry
  have lfCr : readByteReg (putCharDispatch st) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [frame.registers]
    exact cr
  have lf := (put_lf_execution dispatch.2.2.1 lfIp world).1 auxiliary
  have lfFrame := put_lf_frame (putCharDispatch st) auxiliary
  have firstOutside : OutsideInterpreterWriteFrame st (putCharCompare st) := by
    intro point beyond
    exact congrFun compareMemory point
  have secondOutside : OutsideInterpreterWriteFrame (putCharCompare st) (putCharDispatch st) := by
    intro point beyond
    exact congrFun frame.memory point
  have thirdOutside : OutsideInterpreterWriteFrame (putCharDispatch st)
      (putLfState auxiliary (putCharDispatch st)) := by
    intro point beyond
    exact congrFun lfFrame.1 point
  have active : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active2 : ¬ceiling<((putCharCompare st).regs .sp).toNat := by
    rw [compareSp]
    exact active
  have active3 : ¬ceiling<((putCharDispatch st).regs .sp).toNat := by
    rw [frame.registers]
    exact active
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      3 st (putLfState auxiliary (putCharDispatch st)) world world [] :=
    .cpu active (cr_site_step code .compare entry false) firstOutside
      (.cpu active2 (cr_site_step compareCode .branch compareIp false) secondOutside
        (.cpu active3 (cr_site_step dispatch.2.2.1 .lf lfIp auxiliary) thirdOutside (.zero _ _)))
  exact ⟨actualPrefix,lf.2.2.2,lf.2.2.1,(put_lf_character auxiliary lfCr).1,
    (lfFrame.2.2.1 .sp (by decide)).trans (congrFun frame.registers .sp),
    lfFrame.2.1.trans frame.segments⟩

/-- First real service followed by three CPU edges constructs the actual
LF149 entry, including the original full caller/byte/register frame. -/
theorem admitted_print_character_cr_lf_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (initial : Compatible before world)
    (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
    (auxiliary : Bool) :
    AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (first.firmwareCount+6) before (putCharLfStart auxiliary first.exited)
      world first.after [.teletype first.request] ∧
    PutCharCrPrefixPost before (putCharLfStart auxiliary first.exited) first.request world first.after ∧
    Compatible (putCharLfStart auxiliary first.exited) first.after := by
  have moved := put_char_request_frame before
  have requestSp := moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  obtain ⟨servicePrefix,biosPost,serviceCompatible⟩ :=
    admitted_putchar_request_service_prefix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) transport code entry layout (Nat.le_refl _) initial first
  have serviceCode := put_char_bios_code requestLayout biosPost
    (show RuntimeCodeLoaded (putCharRequestState before) from code)
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceSp : (iretData first.exited).regs .sp=before.regs .sp :=
    biosPost.stack.trans requestSp
  have serviceCr : readByteReg (iretData first.exited) .al=BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact cr
  obtain ⟨cpuPrefix,lfCode,lfIp,lfCharacter,lfSp,lfSegments⟩ :=
    admitted_cr_dispatch_xor_prefix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) first.after auxiliary
      serviceCode biosPost.entry serviceCr
      (by simpa only [serviceSp] using Nat.le_refl (before.regs .sp).toNat)
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (first.firmwareCount+6) before (putCharLfStart auxiliary first.exited)
      world first.after [.teletype first.request] := by
    simpa only [putCharLfStart,List.append_nil,
      show 1+(first.firmwareCount+2)+3=first.firmwareCount+6 from by omega]
      using servicePrefix.append_prefix cpuPrefix
  let rawFirst := first.toRawWitness
  have original := put_char_cr_prefix_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
  exact ⟨whole,original.2.2,AdmittedBiosPrefix.compatible transport whole initial⟩

end SectorLisp.X86.FirmwareAdmittedCrCharacterDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCrCharacterDraft.admitted_cr_dispatch_xor_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedCrCharacterDraft.admitted_print_character_cr_lf_prefix


namespace SectorLisp.X86.FirmwareAdmittedNonCrCharacterObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuHeadDraft FirmwareAdmittedIoObservedHeadDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original admitted149 observation
supplies its real MOV, service witness and same153 suffix. Only the pure
runtime suffix is calibrated by forward erasure of that actual suffix.
No raw tail is lifted and no global raw firmware environment is assumed. -/
theorem admitted_print_character_noncr_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ witness : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world,
      count=witness.firmwareCount+7 ∧ after=witness.after ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after := by
  have active : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨requestCount,middle,firstCost,firstStep,firstFrame,firstTail⟩ :=
    admitted_until_runtime_cpu_head (put_char_trace_decode code .request entry) active run
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have same := exactCPU middle (ArchitectureCore.base_step_lift firstStep)
  rw [same] at firstStep firstFrame firstTail
  have requestPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (putCharRequestState before) world world [] :=
    .cpu active firstStep firstFrame (.zero _ _)
  have requestCompatible := AdmittedBiosPrefix.compatible transport requestPrefix initial
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  obtain ⟨witness,remaining,tailEvents,serviceCost,eventOrder,last,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness
      (halt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      transport requestCode requestIp (by rw [requestSp]; exact active) requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceSp : (iretData witness.exited).regs .sp=before.regs .sp :=
    biosPost.stack.trans requestSp
  have serviceNotCr : readByteReg (iretData witness.exited) .al≠BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact notCr
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨emptyCount,tailCost,rawTail,tailCode,returnPost⟩ :=
    put_char_bounded_until_return (ceiling := (before.regs .sp).toNat) serviceCode biosPost.entry
      (by rw [serviceSp]; exact Nat.le_refl _) excluded serviceNotCr (admitted_until_erases last)
  have crossed : (before.regs .sp).toNat<((putCharReturn (iretData witness.exited)).regs .sp).toNat := by
    rw [returnPost.stack,serviceSp]
    change (before.regs .sp).toNat<((before.regs .sp).toNat+2)%65536
    have upper := layout.upper
    omega
  obtain ⟨emptyZero,stateSame,worldSame,tailEmpty⟩ := bios_until_at_stop rawTail crossed
  let rawWitness := witness.toRawWitness
  have original := put_char_single_execution code entry cs requestLayout notCr
    rawWitness.valid rawWitness.firmware rawWitness.returned rawWitness.service rawWitness.abi
  have post := print_character_single_post rep notCr original.2.2
  dsimp only [rawWitness,AdmittedTeletypeFirmwareWitness.toRawWitness] at post
  rw [stateSame,worldSame] at post
  have requestSame : witness.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    have request := biosPost.request.trans moved.2.1
    simpa only [teletypeRequest,rep.page,rep.color] using request
  have eventsSame : events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    rw [tailEmpty] at eventOrder
    simpa only [characterRequests,if_neg notCr,List.map_cons,List.map_nil,requestSame] using eventOrder
  have raw := bios_until_raw (admitted_until_erases run)
  exact ⟨witness,by omega,worldSame.symm,eventsSame,post,
    bios_until_steps (admitted_until_erases run),raw,bios_execution_observed raw,
    admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedNonCrCharacterObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNonCrCharacterObservedDraft.admitted_print_character_noncr_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedCrCharacterDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTransportDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedNonCrCharacterDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Two independent actual witnesses
are tied to the first request and the actual LF request in its resulting world.
Depends on currentCR129/currentnonCR185; no successful caller trace supplied. -/

/-- The full CR path retains both real firmware counts and arbitrary XOR AF. -/
theorem admitted_print_character_cr_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (initial : Compatible before world)
    (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
    (auxiliary : Bool)
    (second : AdmittedTeletypeFirmwareWitness Protected
      (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after) :
    AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
      world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
    PrintCharacterPost context before (putCharReturn (iretData second.exited)) world second.after ∧
    ArchitectureCore.Steps (first.firmwareCount+second.firmwareCount+13)
      before (putCharReturn (iretData second.exited)) ∧
    BiosExecution (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
      world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
    observeBiosEvents world ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)=some second.after ∧
    Compatible (putCharReturn (iretData second.exited)) second.after := by
  obtain ⟨firstPrefix,prefixPost,lfCompatible⟩ := admitted_print_character_cr_lf_prefix
    (Protected := Protected) transport code entry layout cs cr initial first auxiliary
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun prefixPost.segments .ss).trans layout.ss,
      by rw [prefixPost.stack]; exact layout.lower,
      by rw [prefixPost.stack]; exact layout.upper⟩
  have lfCs : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 := by
    rw [prefixPost.segments]
    exact cs
  have bx : (putCharLfStart auxiliary first.exited).regs .bx=before.regs .bx :=
    prefixPost.registers .bx (by decide)
  have lfRep : PrintContextRep context (putCharLfStart auxiliary first.exited) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color
  have lfNotCr : readByteReg (putCharLfStart auxiliary first.exited) .al ≠ BitVec.ofNat 8 13 := by
    rw [prefixPost.character]
    decide
  obtain ⟨secondRun,secondPost,secondCpu,secondBios,secondObserved,finalCompatible⟩ :=
    admitted_print_character_noncr_first_return (Protected := Protected) transport
      prefixPost.code prefixPost.entry lfLayout lfCs lfRep lfNotCr lfCompatible second
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (second.firmwareCount+7) (putCharLfStart auxiliary first.exited)
      (putCharReturn (iretData second.exited)) first.after second.after
      ((characterRequests context (readByteReg (putCharLfStart auxiliary first.exited) .al)).map BiosEvent.teletype) := by
    simpa only [prefixPost.stack] using secondRun
  have firstRequest : first.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    simpa only [teletypeRequest,rep.page,rep.color] using prefixPost.request
  have secondEvents :
      ((characterRequests context (readByteReg (putCharLfStart auxiliary first.exited) .al)).map BiosEvent.teletype)=
      [.teletype ⟨BitVec.ofNat 8 10,context.page,context.color⟩] := by
    simp only [prefixPost.character,characterRequests,
      if_neg (by decide : BitVec.ofNat 8 10 ≠ BitVec.ofNat 8 13),List.map_cons,List.map_nil]
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
      world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    have combined := firstPrefix.append_until parentTail
    rw [secondEvents] at combined
    simpa only [show (first.firmwareCount+6)+(second.firmwareCount+7)=
      first.firmwareCount+second.firmwareCount+13 from by omega,
      secondEvents,firstRequest,characterRequests,if_pos cr,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using combined
  -- Only after the full genuine Until is constructed, reuse original pure
  -- CR/character post calibration from the two actual raw witness erasures.
  have moved := put_char_request_frame before
  have requestSp := moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  let rawFirst := first.toRawWitness
  let rawSecond := second.toRawWitness
  have original := put_char_cr_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
    rawSecond.valid rawSecond.firmware rawSecond.returned rawSecond.service rawSecond.abi
  have post := print_character_cr_post rep cr prefixPost.character original.2.2
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨whole,post,bios_until_steps (admitted_until_erases whole),raw,
    bios_execution_observed raw,admitted_until_compatible_new transport whole initial⟩

end SectorLisp.X86.FirmwareAdmittedCrCharacterDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCrCharacterDraft.admitted_print_character_cr_first_return


namespace SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuHeadDraft FirmwareAdmittedIoObservedHeadDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedNonCrCharacterObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Extract both actual first-outer-IRET
witnesses and XOR AF from the original SAME observation. The pure153 suffix
inside currentnonCR87 is only forward-erased. No raw-to-admitted inverse,
global raw environment or supplied callee completion/endpoint appears. -/
theorem admitted_print_character_cr_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (cr : readByteReg before .al=BitVec.ofNat 8 13) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
      (auxiliary : Bool)
      (second : AdmittedTeletypeFirmwareWitness Protected
        (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after),
      count=first.firmwareCount+second.firmwareCount+13 ∧ after=second.after ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after := by
  have active : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨requestCount,middle,firstCost,firstStep,firstFrame,firstTail⟩ :=
    admitted_until_runtime_cpu_head (put_char_trace_decode code .request entry) active run
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have same := exactCPU middle (ArchitectureCore.base_step_lift firstStep)
  rw [same] at firstStep firstFrame firstTail
  have requestPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (putCharRequestState before) world world [] :=
    .cpu active firstStep firstFrame (.zero _ _)
  have requestCompatible := AdmittedBiosPrefix.compatible transport requestPrefix initial
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  obtain ⟨first,remaining,tailEvents,serviceCost,eventOrder,last,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness
      (halt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      transport requestCode requestIp (by rw [requestSp]; exact active) requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceSp : (iretData first.exited).regs .sp=before.regs .sp :=
    biosPost.stack.trans requestSp
  have serviceCr : readByteReg (iretData first.exited) .al=BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact cr
  obtain ⟨auxiliary,lfCount,dispatchCost,lfTail,lfCompatible,lfCode,lfIp,lfCharacter,lfSp⟩ :=
    admitted_cr_three_observed_suffix (ceiling := (before.regs .sp).toNat)
      transport serviceCode biosPost.entry serviceCr
      (by rw [serviceSp]; exact Nat.le_refl _) serviceCompatible last
  let rawFirst := first.toRawWitness
  have originalPrefix := put_char_cr_prefix_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
  have prefixPost := originalPrefix.2.2
  dsimp only [rawFirst,AdmittedTeletypeFirmwareWitness.toRawWitness] at prefixPost
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun prefixPost.segments .ss).trans layout.ss,
      by rw [prefixPost.stack]; exact layout.lower,
      by rw [prefixPost.stack]; exact layout.upper⟩
  have lfCs : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 := by
    rw [prefixPost.segments]
    exact cs
  have bx : (putCharLfStart auxiliary first.exited).regs .bx=before.regs .bx :=
    prefixPost.registers .bx (by decide)
  have lfRep : PrintContextRep context (putCharLfStart auxiliary first.exited) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color
  have lfNotCr : readByteReg (putCharLfStart auxiliary first.exited) .al≠BitVec.ofNat 8 13 := by
    rw [prefixPost.character]
    decide
  have ownLfTail : AdmittedBiosUntil Protected
      (fun current => ((putCharLfStart auxiliary first.exited).regs .sp).toNat<(current.regs .sp).toNat)
      lfCount (putCharLfStart auxiliary first.exited) out first.after after tailEvents := by
    change AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      lfCount (putCharLfStart auxiliary first.exited) out first.after after tailEvents at lfTail
    simpa only [prefixPost.stack] using lfTail
  obtain ⟨second,secondCost,secondWorld,secondEvents,secondPost,secondCpu,secondBios,
      secondObserved,secondCompatible⟩ :=
    admitted_print_character_noncr_observed_first_return (Protected := Protected)
      transport lfCode lfIp lfLayout lfCs lfRep lfNotCr lfCompatible ownLfTail
  have firstRequest : first.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    simpa only [teletypeRequest,rep.page,rep.color] using prefixPost.request
  have eventsSame : events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    rw [secondEvents] at eventOrder
    simpa only [lfCharacter,prefixPost.character,characterRequests,
      if_neg (by decide : BitVec.ofNat 8 10≠BitVec.ofNat 8 13),if_pos cr,
      List.map_cons,List.map_nil,firstRequest] using eventOrder
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    have dx := prefixPost.registers .dx (by decide)
    change (putLfState auxiliary (putCharDispatch (iretData first.exited))).regs .dx=before.regs .dx at dx
    have ten : (BitVec.ofNat 8 10).toNat=10 := by decide
    simpa only [printRegistersOf,putCharacter,putCharLfStart,lfCharacter,prefixPost.character,ten,
      if_neg (by decide : BitVec.ofNat 8 10≠BitVec.ofNat 8 13),if_pos cr,dx] using secondPost.pair
  have teletype : after.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [secondPost.teletype,prefixPost.teletype,firstRequest]
    simp only [lfCharacter,prefixPost.character,characterRequests,
      if_neg (by decide : BitVec.ofNat 8 10≠BitVec.ofNat 8 13),if_pos cr,
      List.append_assoc,List.cons_append,List.nil_append]
  have oldCaller : loadWord (putCharLfStart auxiliary first.exited) .ss
      ((putCharLfStart auxiliary first.exited).regs .sp)=loadWord before .ss (before.regs .sp) := by
    rw [prefixPost.stack]
    exact prefixPost.callerWords (before.regs .sp) (Nat.le_refl _) layout.upper
  have bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point := by
    intro point protectedByte
    have transported : PutCharBootProtected (putCharLfStart auxiliary first.exited) point := by
      unfold PutCharBootProtected
      rw [prefixPost.stack]
      exact protectedByte
    exact (secondPost.bytes point transported).trans (prefixPost.bytes point protectedByte)
  have post : PrintCharacterPost context before out world after :=
    ⟨pair,secondPost.context,secondPost.queue.trans prefixPost.queue,teletype,
      secondPost.returned.trans oldCaller,
      by rw [secondPost.stack,lfSp,serviceSp],secondPost.code,
      secondPost.segments.trans prefixPost.segments,
      (fun reg notAx notDx notSp => (secondPost.registers reg notAx notDx notSp).trans
        (prefixPost.registers reg notAx)),
      secondPost.direction.trans prefixPost.direction,
      secondPost.interrupt.trans prefixPost.interrupt,secondPost.trap.trans prefixPost.trap,bytes⟩
  have raw := bios_until_raw (admitted_until_erases run)
  exact ⟨first,auxiliary,second,by omega,secondWorld,eventsSame,post,
    bios_until_steps (admitted_until_erases run),raw,bios_execution_observed raw,
    admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCrCharacterObservedDraft.admitted_print_character_cr_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedCharacterSupplyDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedNonCrCharacterDraft FirmwareAdmittedCrCharacterDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Input-dependent supply of independent
first-outer-IRET witnesses, not a successful character trace or machine result.
Availability of this supply and both branches' remote host elaboration remain unproved. -/

@[irreducible] def print_character_lf_request (auxiliary : Bool) (exited : State) : State :=
  putCharRequestState (putCharLfStart auxiliary exited)

inductive AdmittedPrintCharacterFirmware (Protected : Address → Prop)
    (before : State) (world : BiosWorld) : Type where
  | single (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
      (video : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world) :
      AdmittedPrintCharacterFirmware Protected before world
  | cr (isCr : readByteReg before .al=BitVec.ofNat 8 13)
      (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
      (auxiliary : Bool)
      (second : AdmittedTeletypeFirmwareWitness Protected
        (print_character_lf_request auxiliary first.exited) first.after) :
      AdmittedPrintCharacterFirmware Protected before world

/-- Both actual149 paths produce the same complete original character contract.
No global raw firmware environment or raw-to-admitted inverse is used. -/
theorem admitted_print_character_supplied_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (initial : Compatible before world)
    (supply : AdmittedPrintCharacterFirmware Protected before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      observeBiosEvents world ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)=some after ∧
      Compatible out after := by
  cases supply with
  | single notCr video =>
    exact ⟨video.firmwareCount+7,putCharReturn (iretData video.exited),video.after,
      admitted_print_character_noncr_first_return (Protected := Protected)
        transport code entry layout cs rep notCr initial video⟩
  | cr isCr first auxiliary second =>
    unfold print_character_lf_request at second
    exact ⟨first.firmwareCount+second.firmwareCount+13,
      putCharReturn (iretData second.exited),second.after,
      admitted_print_character_cr_first_return (Protected := Protected)
        transport code entry layout cs rep isCr initial first auxiliary second⟩

end SectorLisp.X86.FirmwareAdmittedCharacterSupplyDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterSupplyDraft.admitted_print_character_supplied_first_return


namespace SectorLisp.X86.FirmwareAdmittedCharacterObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedNonCrCharacterObservedDraft FirmwareAdmittedCrCharacterObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both original149 observations produce
one common complete character contract. Actual service witnesses and XOR AF
are derived from the input trace, never assumed as successful caller results. -/
theorem admitted_print_character_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after := by
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,cost,afterSame,eventSame,post,cpu,bios,observed,compatible⟩ :=
      admitted_print_character_cr_observed_first_return (Protected := Protected)
        transport code entry layout cs rep cr initial run
    exact ⟨eventSame,post,cpu,bios,observed,compatible⟩
  · obtain ⟨witness,cost,afterSame,eventSame,post,cpu,bios,observed,compatible⟩ :=
      admitted_print_character_noncr_observed_first_return (Protected := Protected)
        transport code entry layout cs rep cr initial run
    exact ⟨eventSame,post,cpu,bios,observed,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCharacterObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterObservedDraft.admitted_print_character_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedNameCallObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedSpCutDraft FirmwareAdmittedCharacterObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real CALL167 saves170 and reaches149;
its original SAME CPU frame and lower-SP childcut feed currentCharacter36.
The original complete name/caller resources and all original18outputs plus
Compatible LAST are retained. No global raw firmware environment or child
success/count/frame/endpoint assumption. Host needs CPUChoices81, real
AdmittedSpCut, currentCharacter36 and real PrintAtomCallFrames providers. -/

/-- From one complete actual printer caller-return path at167, extract its
real CALL and first PutChar return segment, retaining the same outer-guarded
actualPrefix, remaining trace, actual counts/world/events and name/caller frame.
The innerSP endpoint follows the original observed outerSP stop and CALL-2;
the actual character theorem then derives170/SP/name and semantic requests.
No child segmentation, successful printer post, selected firmware or count
matching premise is supplied. Name-byte resources and BIOS ABI are initial. -/
theorem admitted_print_atom_call_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (characterCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      count=1+characterCount+remaining ∧ events=characterEvents++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining stopped out next after tailEvents ∧
      characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype ∧
      stopped.ip=170 ∧ stopped.regs .sp=before.regs .sp ∧ SymbolName stopped offset name ∧
      PrintCharacterPost context (printAtomCall before) stopped world next ∧
      BiosExecution (1+characterCount) before stopped world next characterEvents ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord stopped .ss caller=loadWord before .ss caller) ∧ Compatible stopped next := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext : PrintContextRep context (printAtomCall before) := by
    constructor
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/256)=context.page
      rw [registers.2.1 .bx (by decide)]
      exact rep.page
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/1)=context.color
      rw [registers.2.1 .bx (by decide)]
      exact rep.color
  have calledName := print_atom_call_name represented entry ds ss (by omega) upper (by omega)
  have callRun := print_atom_site_execution code .call entry false world
  have calledStep : FullCore.step before=some (printAtomCall before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 0xffeb))) (length := 3)
      code 167 3 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨callAuxiliary,afterCallCount,callCost,callOutside,afterCall⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => ArchitectureCore.full_step_all_choices calledStep auxiliary)
      (by omega) observed
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (printAtomCall before) world world [] :=
    .cpu (by omega) ⟨callAuxiliary,ArchitectureCore.full_step_all_choices calledStep callAuxiliary⟩
      callOutside (.zero _ _)
  have calledCompatible := AdmittedBiosPrefix.compatible transport callPrefix initial
  obtain ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,cutCost,eventPartition,
      characterRun,guarded,tail,cutCompatible⟩ :=
    admitted_first_sp_cut_compatible
      (childCeiling := ((printAtomCall before).regs .sp).toNat)
      (parentCeiling := (before.regs .sp).toNat)
      (by rw [registers.1,decrement]; omega) transport calledCompatible afterCall
  obtain ⟨eventSound,post,cpu,bios,observation,compatible⟩ :=
    admitted_print_character_observed_first_return (Protected := Protected)
      transport calledCode calledIp calledLayout cs calledContext calledCompatible characterRun
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [registers.2.1 .ax (by decide)]
  have requestEvents : characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype := by
    simpa only [sameAl] using eventSound
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] := callRun.2
  have whole : BiosExecution (1+characterCount) before stopped world next characterEvents := by
    simpa only [List.nil_append] using bios_execution_append callBios bios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stoppedStack : stopped.regs .sp=before.regs .sp := by
    rw [post.stack,registers.1]
    exact stackCancel
  have stoppedName : SymbolName stopped offset name :=
    print_character_name calledName ds post (by rw [registers.1,decrement]; omega)
  refine ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,by omega,eventPartition,
    characterRun,guarded,tail,requestEvents,post.returned.trans (print_atom_call_return_word entry),
    stoppedStack,stoppedName,post,whole,?_,compatible⟩
  intro caller above bound
  exact (print_character_caller_word post calledLayout (by rw [registers.1,decrement]; omega) bound).trans
    (print_atom_call_caller_word entry ss (by omega) upper above bound)


end SectorLisp.X86.FirmwareAdmittedNameCallObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameCallObservedDraft.admitted_print_atom_call_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedCharacterAvailableDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedCharacterSupplyDraft FirmwareAdmittedCrCharacterDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Availability is independent environment
evidence at actualINT151, not a supplied successful character trace. The first
service and genuineCR actualPrefix derive the real second request and Compatibility.
No environment inhabitant or physical firmware termination is claimed. -/
theorem admitted_print_character_firmware_available
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (initial : Compatible before world) (auxiliary : Bool) :
    Nonempty (AdmittedPrintCharacterFirmware Protected before world) := by
  obtain ⟨first⟩ := admitted_putchar_actual_request_firmware_available
    transport availability code entry layout cs initial
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · obtain ⟨actualPrefix,post,compatible⟩ := admitted_print_character_cr_lf_prefix
      (Protected := Protected) transport code entry layout cs cr initial first auxiliary
    have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
      ⟨(congrFun post.segments .ss).trans layout.ss,
        by rw [post.stack]; exact layout.lower,by rw [post.stack]; exact layout.upper⟩
    have lfCs : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 :=
      (congrFun post.segments .cs).trans cs
    obtain ⟨second⟩ := admitted_putchar_actual_request_firmware_available
      transport availability post.code post.entry lfLayout lfCs compatible
    exact ⟨.cr cr first auxiliary (by simpa only [print_character_lf_request] using second)⟩
  · exact ⟨.single cr first⟩

theorem admitted_print_character_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      observeBiosEvents world ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)=some after ∧
      Compatible out after := by
  obtain ⟨supply⟩ := admitted_print_character_firmware_available
    transport availability code entry layout cs initial false
  exact admitted_print_character_supplied_first_return
    (Protected := Protected) transport code entry layout cs rep initial supply

end SectorLisp.X86.FirmwareAdmittedCharacterAvailableDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterAvailableDraft.admitted_print_character_firmware_available
#print axioms SectorLisp.X86.FirmwareAdmittedCharacterAvailableDraft.admitted_print_character_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedPutCharacterObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedSpCutDraft FirmwareAdmittedCharacterObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Generic167 SAME observed leaf, no
SymbolName or firmware availability premise. CALL frame is extracted from
this actual trace; its own endpoint gives the child cut, followed by current
full CharacterObserved. No FirstReturn-to-Observed or raw-to-SAME inverse. -/
/-- From ONE complete observed outer trace at167, extract the actual CALL
and first PutChar return for any SI object. An initial stack ceiling and the
outer halt exclusion imply the inner endpoint; no represented atom name or
successful child result is needed. The full original separator post, actual
event/count/world partition and same remaining outer trace are derived. -/
theorem admitted_print_put_character_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {context : PrintContext} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (initial : Compatible before world)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (characterCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      count=1+characterCount+remaining ∧ events=characterEvents++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      AdmittedBiosPrefix Protected halt characterCount (printAtomCall before) stopped world next characterEvents ∧
      AdmittedBiosUntil Protected halt remaining stopped out next after tailEvents ∧
      characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype ∧
      PrintPutCharacterPost context before stopped world next ∧
      ArchitectureCore.Steps (1+characterCount) before stopped ∧
      BiosExecution (1+characterCount) before stopped world next characterEvents ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord stopped .ss caller=loadWord before .ss caller) ∧ Compatible stopped next := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext : PrintContextRep context (printAtomCall before) := by
    constructor
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/256)=context.page
      rw [registers.2.1 .bx (by decide)]
      exact rep.page
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/1)=context.color
      rw [registers.2.1 .bx (by decide)]
      exact rep.color
  have callRun := print_atom_site_execution code .call entry false world
  have calledStep : FullCore.step before=some (printAtomCall before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 0xffeb))) (length := 3)
      code 167 3 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨callAuxiliary,afterCallCount,callCost,callOutside,afterCall⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => ArchitectureCore.full_step_all_choices calledStep auxiliary)
      (excluded before bounded) observed
  have callPrefix : AdmittedBiosPrefix Protected halt 1 before (printAtomCall before) world world [] :=
    .cpu (excluded before bounded) ⟨callAuxiliary,ArchitectureCore.full_step_all_choices calledStep callAuxiliary⟩
      callOutside (.zero _ _)
  have calledCompatible := callPrefix.compatible transport initial
  have endpoint : ((printAtomCall before).regs .sp).toNat<(out.regs .sp).toNat := by
    have stopped := admitted_until_stopped afterCall
    have beyond : ceiling<(out.regs .sp).toNat := by
      by_cases within : (out.regs .sp).toNat≤ceiling
      · exact False.elim (excluded out within stopped)
      · omega
    rw [registers.1,decrement]
    omega
  obtain ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,cutCost,eventPartition,
    characterRun,guarded,tail⟩ := admitted_until_first_cut
      (childHalt := fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
      afterCall endpoint
  obtain ⟨eventSound,charPost,cpu,bios,observation,compatible⟩ :=
    admitted_print_character_observed_first_return (Protected := Protected)
      transport calledCode calledIp calledLayout cs calledContext calledCompatible characterRun
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [registers.2.1 .ax (by decide)]
  have requestEvents : characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype := by
    simpa only [sameAl] using eventSound
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] := callRun.2
  have whole : BiosExecution (1+characterCount) before stopped world next characterEvents := by
    simpa only [List.nil_append] using bios_execution_append callBios bios
  have pair : printRegistersOf stopped=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    rw [charPost.pair,sameAl]
    unfold putCharacter printRegistersOf
    rw [registers.2.1 .dx (by decide)]
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : stopped.regs .sp=before.regs .sp := by
    rw [charPost.stack,registers.1]
    exact stackCancel
  have output : next.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [charPost.teletype,sameAl]
  have outRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → stopped.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (registers.2.1 reg notSp)
  have bytes : ∀ point, PrintNameBootProtected before point → stopped.memory point=before.memory point := by
    intro point protection
    exact print_call_character_byte_frame entry ss lower upper charPost protection
  have post : PrintPutCharacterPost context before stopped world next :=
    ⟨charPost.returned.trans (print_atom_call_return_word entry),stack,pair,charPost.context,charPost.code,
      charPost.segments.trans registers.2.2.1,
      charPost.direction.trans (congrArg (fun f => f.direction) registers.2.2.2),
      charPost.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2),
      charPost.trap.trans (congrArg (fun f => f.trap) registers.2.2.2),
      outRegisters,bytes,charPost.queue,output⟩
  refine ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,by omega,eventPartition,
    characterRun,guarded,tail,requestEvents,post,bios_execution_steps whole,whole,?_,compatible⟩
  intro caller above bound
  exact (print_character_caller_word charPost calledLayout (by rw [registers.1,decrement]; omega) bound).trans
    (print_atom_call_caller_word entry ss (by omega) upper above bound)


end SectorLisp.X86.FirmwareAdmittedPutCharacterObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPutCharacterObservedCurrentDraft.admitted_print_put_character_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedCloseObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedListTailObservedCurrentDraft FirmwareAdmittedCharacterObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual MOV145/XOR147 auxiliary
and SAME149 suffix are extracted from the original trace. CharacterObserved
consumes this suffix; full original close post, world/events and compatibility
are retained. No availability or successful childtrace is a premise. -/
private theorem close_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Invert the actual MOV145/XOR147 actualPrefix with its observed XOR AF.
The same outer first-stop trace reaches149 with the derived closing byte41
and the complete original actualPrefix frame; no selected byte or callee output. -/
theorem admitted_print_list_bounded_until_close_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printListClosePrefix auxiliary before) out world after events ∧
      PrintListClosePrefixPost before (printListClosePrefix auxiliary before) ∧
      ArchitectureCore.Steps 2 before (printListClosePrefix auxiliary before) ∧
      BiosExecution 2 before (printListClosePrefix auxiliary before) world world [] ∧ Compatible (printListClosePrefix auxiliary before) world := by
  obtain ⟨moveAuxiliary,moveCount,moveCost,moveTail,moveCompatible⟩ :=
    admitted_print_list_until_cpu_head transport code .close entry (excluded before bounded) initial observed
  change AdmittedBiosUntil Protected halt moveCount (printListCloseMove before) out world after events at moveTail
  have moveCode : RuntimeCodeLoaded (printListCloseMove before) := code
  have moveIp : (printListCloseMove before).ip=147 := by
    change before.ip+2=147
    rw [entry]
    rfl
  have moveSp : (printListCloseMove before).regs .sp=before.regs .sp := rfl
  obtain ⟨auxiliary,remaining,xorCost,tail,compatible⟩ :=
    admitted_print_list_until_cpu_head transport moveCode .closeXor moveIp
      (excluded _ (by simpa only [moveSp] using bounded)) moveCompatible moveTail
  change AdmittedBiosUntil Protected halt remaining (printListClosePrefix auxiliary before) out world after events at tail
  have execution := print_list_close_prefix_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2,execution.1,execution.2.1,compatible⟩

/-- Every actual145 first-SP-return derives the real closing instructions,
then the same actual149 PutChar/firmware/RET. The complete original close
post, raw register semantics, caller and semantic event order are derived
for the actual endpoint/world with explicit firmware preservation only. -/
theorem admitted_print_list_close_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintListClosePost context before out world after ∧
    events=(characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧ observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,characterCount,prefixCost,tail,closeFrame,prefixCpu,prefixBios,prefixCompatible⟩ :=
    admitted_print_list_bounded_until_close_prefix transport code entry (Nat.le_refl _) excluded initial observed
  have prefixStack : (printListClosePrefix auxiliary before).regs .sp=before.regs .sp :=
    closeFrame.registers .sp (by decide)
  have prefixCS : (printListClosePrefix auxiliary before).segments .cs=0x7c0 :=
    (congrFun closeFrame.segments .cs).trans cs
  have prefixSS : (printListClosePrefix auxiliary before).segments .ss=0x7c0 :=
    (congrFun closeFrame.segments .ss).trans ss
  have layout : InterruptLayout (printListClosePrefix auxiliary before) :=
    ⟨prefixSS,by rw [prefixStack]; exact lower,by rw [prefixStack]; exact upper⟩
  have prefixContext := close_context rep (closeFrame.registers .bx (by decide))
  have characterRun : AdmittedBiosUntil Protected
      (fun current => ((printListClosePrefix auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      characterCount (printListClosePrefix auxiliary before) out world after events := by
    simpa only [prefixStack] using tail
  obtain ⟨eventSound,charPost,charCpu,charBios,observation,compatible⟩ :=
    admitted_print_character_observed_first_return (Protected := Protected)
      transport closeFrame.code closeFrame.entry layout prefixCS prefixContext prefixCompatible characterRun
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [charPost.returned]
    unfold loadWord
    rw [closeFrame.memory,closeFrame.segments,prefixStack]
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [charPost.stack,prefixStack]
  have pair : printRegistersOf out=
      putCharacter (printRegistersOf before) (BitVec.ofNat 8 41) := by
    rw [charPost.pair,closeFrame.character]
    unfold putCharacter printRegistersOf
    rw [closeFrame.registers .dx (by decide)]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (closeFrame.registers reg notAx)
  have bytes : ∀ point, PutCharBootProtected before point →
      out.memory point=before.memory point := by
    intro point protection
    have shifted : PutCharBootProtected (printListClosePrefix auxiliary before) point := by
      unfold PutCharBootProtected
      rw [prefixStack]
      exact protection
    exact (charPost.bytes point shifted).trans (congrFun closeFrame.memory point)
  have output : after.teletype=world.teletype++characterRequests context (BitVec.ofNat 8 41) := by
    rw [charPost.teletype,closeFrame.character]
  have post : PrintListClosePost context before out world after :=
    ⟨returned,stack,pair,charPost.context,charPost.code,charPost.segments.trans closeFrame.segments,registers,
      charPost.direction.trans closeFrame.direction,charPost.interrupt.trans closeFrame.interrupt,
      charPost.trap.trans closeFrame.trap,bytes,charPost.queue,output⟩
  have eventsSound : events=(characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype := by
    simpa only [closeFrame.character] using eventSound
  exact ⟨post,eventsSound,bios_until_steps (admitted_until_erases observed),
    bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedCloseObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCloseObservedCurrentDraft.admitted_print_list_close_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedNameHeadObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedNameByteObservedDraft FirmwareAdmittedNameCallObservedDraft
open FirmwareAdmittedNamePointerObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original PrintNameHeadObserved full
18outputs plus Compatible LAST. Actual174 TEST auxiliary, CALL167 lower-SP
character cut and pointer170 TEST auxiliary all come from the SAME observation.
Currentbyte58/Call125/pointer50 replace only raw firmware-dependent extraction;
original name/source/caller/byte/control/register proofs are retained. -/

private theorem name_head_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- From ONE actual174 complete name-return run with a represented nonzero
byte, extract LODSB/TEST/JNE, actualCALL/PutChar/firmware/RET and TESTSI/JS.
Both logical AF choices come from this run. The same remaining outer-SP trace,
event/count/world partition and reusable head/name/source/caller frames are
derived, not supplied as a successful recursive machine result. -/
theorem admitted_print_name_head_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {totalCount : Nat} {events : List BiosEvent}
    {offset : Nat} {byte : Byte} {rest : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (name : SymbolName before offset (byte::rest))
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+(byte::rest).length<(before.regs .sp).toNat-8)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      totalCount before finalOut world finalAfter events) :
    ∃ (characterCount remaining : Nat) (middle : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      totalCount=characterCount+6+remaining ∧ events=characterEvents++tailEvents ∧
      characterEvents=(characterRequests context byte).map BiosEvent.teletype ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle finalOut next finalAfter tailEvents ∧
      ArchitectureCore.Steps (characterCount+6) before middle ∧
      BiosExecution (characterCount+6) before middle world next characterEvents ∧
      PrintNameHeadPost context before middle byte ∧ SymbolName middle offset (byte::rest) ∧
      SymbolName middle (offset+1) rest ∧ middle.regs .si=BitVec.ofNat 16 (offset+1) ∧
      next.keys=world.keys ∧ next.teletype=world.teletype++characterRequests context byte ∧
      Compatible middle next := by
  have head := print_symbol_name_head name source
  have nonzero : byte ≠ 0 := name.nonzero byte (by simp)
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨byteAuxiliary,byteCount,byteCost,byteTail,byteCompatible,bytePost⟩ :=
    admitted_name_byte_three_observed_suffix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) transport code entry direction (Nat.le_refl _) initial observed
  have bytes := print_atom_byte_execution code entry direction byteAuxiliary world
  have byteEntry : (printAtomByte byteAuxiliary before).ip=167 := by
    rw [bytePost.entry,head,if_neg nonzero]
  have byteStack : (printAtomByte byteAuxiliary before).regs .sp=before.regs .sp :=
    bytePost.registers .sp (by decide) (by decide)
  have byteCS : (printAtomByte byteAuxiliary before).segments .cs=0x7c0 :=
    (congrFun bytePost.segments .cs).trans cs
  have byteDS : (printAtomByte byteAuxiliary before).segments .ds=0x7c0 :=
    (congrFun bytePost.segments .ds).trans ds
  have byteSS : (printAtomByte byteAuxiliary before).segments .ss=0x7c0 :=
    (congrFun bytePost.segments .ss).trans ss
  have byteContext := name_head_context rep (bytePost.registers .bx (by decide) (by decide))
  have byteName := print_byte_name name bytePost
  have callTail : AdmittedBiosUntil Protected
      (fun current => ((printAtomByte byteAuxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      byteCount (printAtomByte byteAuxiliary before) finalOut world finalAfter events := by
    simpa only [byteStack] using byteTail
  obtain ⟨count,afterCallCount,callOut,after,characterEvents,tailEvents,callCost,eventPartition,
    characterRun,characterGuarded,afterCharacter,callEvents,returnIp,returnStack,callName,charPost,callBios,caller,callCompatible⟩ :=
    admitted_print_atom_call_observed_segment (Protected := Protected) transport bytePost.code byteEntry byteCS byteDS byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper)
      byteContext byteName (by rw [byteStack]; exact separate) byteCompatible callTail
  have callRegisters := print_atom_call_registers (printAtomByte byteAuxiliary before)
  have callSource : callOut.regs .si=before.regs .si+1 :=
    ((charPost.registers .si (by decide) (by decide) (by decide)).trans
      (callRegisters.2.1 .si (by decide))).trans bytePost.source
  have callSourceWord : callOut.regs .si=BitVec.ofNat 16 (offset+1) := by
    rw [callSource,source]
    change BitVec.ofNat 16 offset+BitVec.ofNat 16 1=BitVec.ofNat 16 (offset+1)
    rw [BitVec.ofNat_add_ofNat]
  have sourceBound : (callOut.regs .si).toNat<32768 := by
    rw [callSourceWord]
    simp only [BitVec.toNat_ofNat]
    have bound := name.bound
    simp only [List.length_cons] at bound
    omega
  have callerTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      afterCallCount callOut finalOut after finalAfter tailEvents := by
    simpa only [byteStack] using afterCharacter
  have callStack : callOut.regs .sp=before.regs .sp := returnStack.trans byteStack
  obtain ⟨pointerAuxiliary,remaining,pointerCost,tail,pointerCode,pointerFrame,pointerCompatible⟩ :=
    admitted_name_pointer_two_observed_suffix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) transport charPost.code returnIp
      (by simpa only [callStack] using Nat.le_refl (before.regs .sp).toNat) callCompatible callerTail
  have pointer := print_pointer_dispatch_execution charPost.code returnIp pointerAuxiliary after
  have frame := pointer.2.2
  have nextIp := print_pointer_dispatch_ip pointerAuxiliary returnIp sourceBound
  have calledAl : readByteReg (printAtomCall (printAtomByte byteAuxiliary before)) .al=byte := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [callRegisters.2.1 .ax (by decide)]
    exact bytePost.character.trans head
  have pairCall : printRegistersOf callOut=putCharacter (printRegistersOf before) byte := by
    rw [charPost.pair,calledAl]
    unfold putCharacter printRegistersOf
    rw [callRegisters.2.1 .dx (by decide),bytePost.registers .dx (by decide) (by decide)]
  have pairNext : printRegistersOf (printPointerDispatch pointerAuxiliary callOut)=
      putCharacter (printRegistersOf before) byte := by
    unfold printRegistersOf
    rw [frame.registers]
    exact pairCall
  have sameByteAl : readByteReg (printAtomByte byteAuxiliary before) .al=byte := bytePost.character.trans head
  have callRun : BiosExecution (1+count) (printAtomByte byteAuxiliary before) callOut world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [callEvents,sameByteAl] using callBios
  have run : BiosExecution (count+6) before (printPointerDispatch pointerAuxiliary callOut) world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      bios_execution_append bytes.2.1 (bios_execution_append callRun pointer.1)
  have nextStack : (printPointerDispatch pointerAuxiliary callOut).regs .sp=before.regs .sp :=
    ((congrFun frame.registers .sp).trans returnStack).trans byteStack
  have nextSource : (printPointerDispatch pointerAuxiliary callOut).regs .si=before.regs .si+1 :=
    (congrFun frame.registers .si).trans callSource
  have nextSegments : (printPointerDispatch pointerAuxiliary callOut).segments=before.segments :=
    ((frame.segments.trans charPost.segments).trans callRegisters.2.2.1).trans bytePost.segments
  have nextDirection : (printPointerDispatch pointerAuxiliary callOut).flags.direction=before.flags.direction :=
    ((frame.direction.trans charPost.direction).trans
      (congrArg (fun f => f.direction) callRegisters.2.2.2)).trans bytePost.direction
  have nextInterrupt : (printPointerDispatch pointerAuxiliary callOut).flags.interrupt=before.flags.interrupt :=
    ((frame.interrupt.trans charPost.interrupt).trans
      (congrArg (fun f => f.interrupt) callRegisters.2.2.2)).trans bytePost.interrupt
  have nextTrap : (printPointerDispatch pointerAuxiliary callOut).flags.trap=before.flags.trap :=
    ((frame.trap.trans charPost.trap).trans
      (congrArg (fun f => f.trap) callRegisters.2.2.2)).trans bytePost.trap
  have nextRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp →
      (printPointerDispatch pointerAuxiliary callOut).regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (((congrFun frame.registers reg).trans (charPost.registers reg notAx notDx notSp)).trans
      (callRegisters.2.1 reg notSp)).trans (bytePost.registers reg notAx notSi)
  have nextBytes : ∀ point, PrintNameBootProtected before point →
      (printPointerDispatch pointerAuxiliary callOut).memory point=before.memory point := by
    intro point protection
    rw [frame.memory]
    have shifted : PrintNameBootProtected (printAtomByte byteAuxiliary before) point :=
      print_name_protection_transport byteStack protection
    exact (print_call_character_byte_frame byteEntry byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper) charPost shifted).trans
      (congrFun bytePost.memory point)
  have nextContext : PrintContextRep context (printPointerDispatch pointerAuxiliary callOut) :=
    name_head_context rep (nextRegisters .bx (by decide) (by decide) (by decide) (by decide))
  have post : PrintNameHeadPost context before (printPointerDispatch pointerAuxiliary callOut) byte :=
    ⟨nextIp,pointer.2.1,nextStack,nextSource,pairNext,nextContext,nextSegments,
      nextDirection,nextInterrupt,nextTrap,nextRegisters,nextBytes⟩
  have nextName := print_control_name callName frame
  have nextSourceWord : (printPointerDispatch pointerAuxiliary callOut).regs .si=BitVec.ofNat 16 (offset+1) :=
    (congrFun frame.registers .si).trans callSourceWord
  have output : after.teletype=world.teletype++characterRequests context byte := by
    rw [charPost.teletype,calledAl]
  have eventSound : characterEvents=(characterRequests context byte).map BiosEvent.teletype := by
    simpa only [sameByteAl] using callEvents
  have actualHead : BiosExecution (count+6) before (printPointerDispatch pointerAuxiliary callOut)
      world after characterEvents := by
    rw [eventSound]
    exact run
  exact ⟨count,remaining,printPointerDispatch pointerAuxiliary callOut,after,characterEvents,tailEvents,
    by omega,eventPartition,eventSound,tail,bios_execution_steps actualHead,actualHead,
    post,nextName,print_symbol_name_tail nextName,nextSourceWord,charPost.queue,output,pointerCompatible⟩


end SectorLisp.X86.FirmwareAdmittedNameHeadObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameHeadObservedDraft.admitted_print_name_head_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedCharacterAvailableDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Independent actual151 firmware
availability is an explicit environment input, with no claimed inhabitant.
Returning to170 restores parentSP, so the whole result is a parent PREFIX. -/
theorem admitted_name_call_character_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps (1+count) before out ∧
      BiosExecution (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      out.ip=170 ∧ out.regs .sp=before.regs .sp ∧
      SymbolName out offset name ∧
      PrintCharacterPost context (printAtomCall before) out world after ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord out .ss caller=loadWord before .ss caller) ∧
      Compatible out after := by
  obtain ⟨callPrefix,calledCode,calledIp,calledLayout,calledContext,calledName,
    saved,calledSp,callerFrame,calledCompatible⟩ := admitted_name_call_one_prefix_resources
      (Protected := Protected) transport code entry cs ds ss lower upper rep represented separate initial
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledCs : (printAtomCall before).segments .cs=0x7c0 :=
    (congrFun registers.2.2.1 .cs).trans cs
  obtain ⟨count,out,after,childUntil,post,cpu,bios,eventSound,compatible⟩ :=
    admitted_print_character_available_first_return
      (Protected := Protected) transport availability calledCode calledIp calledLayout calledCs
        calledContext calledCompatible
  have childParent := admitted_child_until_parent_prefix
    (parentHalt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    (fun current hit => by
      change ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat
      rw [calledSp,decrement]
      omega) childUntil
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printAtomCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.1 .ax (by decide)]
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (1+count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using callPrefix.append_prefix childParent
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] :=
    (print_atom_site_execution code .call entry false world).2
  have wholeBios : BiosExecution (1+count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using bios_execution_append callBios bios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have outStack : out.regs .sp=before.regs .sp := by
    rw [post.stack,calledSp]
    exact stackCancel
  have outName : SymbolName out offset name :=
    print_character_name calledName ds post (by rw [calledSp,decrement]; omega)
  refine ⟨count,out,after,wholePrefix,bios_execution_steps wholeBios,wholeBios,
    post.returned.trans saved,outStack,outName,post,?_,compatible⟩
  intro caller above bound
  exact (print_character_caller_word post calledLayout
    (by rw [calledSp,decrement]; omega) bound).trans (callerFrame caller above bound)

end SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameCallFirstDraft.admitted_name_call_character_prefix


namespace SectorLisp.X86.FirmwareAdmittedCloseFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedCharacterAvailableDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real MOV145AL46/XOR147AL7
produce41 and naturally149. Independent actual151 availability supplies the
character body; complete caller return is constructed before post calibration. -/
private theorem close_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

theorem admitted_print_close_two_prefix
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    (world : BiosWorld) (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (auxiliary : Bool) (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 before (printListClosePrefix auxiliary before) world world [] ∧
    PrintListClosePrefixPost before (printListClosePrefix auxiliary before) := by
  have moveIp : (printListCloseMove before).ip=147 := by
    change before.ip+2=147
    rw [entry]
    rfl
  have moveCode : RuntimeCodeLoaded (printListCloseMove before) := code
  have moveSp : (printListCloseMove before).regs .sp=before.regs .sp := rfl
  have firstFrame : OutsideInterpreterWriteFrame before (printListCloseMove before) := by
    intro point protection
    rfl
  have secondFrame : OutsideInterpreterWriteFrame (printListCloseMove before)
      (printListClosePrefix auxiliary before) := by
    intro point protection
    rfl
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      2 before (printListClosePrefix auxiliary before) world world [] :=
    .cpu (by omega) ⟨false,print_list_site_step code .close entry false⟩ firstFrame
      (.cpu (by change ¬ceiling<((printListCloseMove before).regs .sp).toNat; rw [moveSp]; omega)
        ⟨auxiliary,print_list_site_step moveCode .closeXor moveIp auxiliary⟩ secondFrame (.zero _ _))
  exact ⟨actualPrefix,(print_list_close_prefix_execution code entry auxiliary world).2.2⟩

theorem admitted_print_close_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (auxiliary : Bool) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) ∧
      PrintListClosePost context before out world after ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) ∧
      observeBiosEvents world ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype)=some after ∧
      Compatible out after := by
  obtain ⟨actualPrefix,closeFrame⟩ := admitted_print_close_two_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat) world code entry auxiliary (Nat.le_refl _)
  have prefixStack : (printListClosePrefix auxiliary before).regs .sp=before.regs .sp :=
    closeFrame.registers .sp (by decide)
  have prefixCS : (printListClosePrefix auxiliary before).segments .cs=0x7c0 :=
    (congrFun closeFrame.segments .cs).trans cs
  have prefixSS : (printListClosePrefix auxiliary before).segments .ss=0x7c0 :=
    (congrFun closeFrame.segments .ss).trans ss
  have layout : InterruptLayout (printListClosePrefix auxiliary before) :=
    ⟨prefixSS,by rw [prefixStack]; exact lower,by rw [prefixStack]; exact upper⟩
  have prefixContext := close_context rep (closeFrame.registers .bx (by decide))
  obtain ⟨characterCount,out,after,characterRun,charPost,charCpu,charBios,observation,compatible⟩ :=
    admitted_print_character_available_first_return (Protected := Protected)
      transport availability closeFrame.code closeFrame.entry layout prefixCS prefixContext
        (actualPrefix.compatible transport initial)
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      characterCount (printListClosePrefix auxiliary before) out world after
      ((characterRequests context (readByteReg (printListClosePrefix auxiliary before) .al)).map BiosEvent.teletype) := by
    simpa only [prefixStack] using characterRun
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (2+characterCount) before out world after
      ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,closeFrame.character] using actualPrefix.append_until parentTail
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [charPost.returned]
    unfold loadWord
    rw [closeFrame.memory,closeFrame.segments,prefixStack]
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [charPost.stack,prefixStack]
  have pair : printRegistersOf out=
      putCharacter (printRegistersOf before) (BitVec.ofNat 8 41) := by
    rw [charPost.pair,closeFrame.character]
    unfold putCharacter printRegistersOf
    rw [closeFrame.registers .dx (by decide)]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (closeFrame.registers reg notAx)
  have bytes : ∀ point, PutCharBootProtected before point →
      out.memory point=before.memory point := by
    intro point protection
    have shifted : PutCharBootProtected (printListClosePrefix auxiliary before) point := by
      unfold PutCharBootProtected
      rw [prefixStack]
      exact protection
    exact (charPost.bytes point shifted).trans (congrFun closeFrame.memory point)
  have output : after.teletype=world.teletype++characterRequests context (BitVec.ofNat 8 41) := by
    rw [charPost.teletype,closeFrame.character]
  have post : PrintListClosePost context before out world after :=
    ⟨returned,stack,pair,charPost.context,charPost.code,charPost.segments.trans closeFrame.segments,registers,
      charPost.direction.trans closeFrame.direction,charPost.interrupt.trans closeFrame.interrupt,
      charPost.trap.trans closeFrame.trap,bytes,charPost.queue,output⟩
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨2+characterCount,out,after,whole,post,bios_until_steps (admitted_until_erases whole),raw,
    bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCloseFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCloseFirstDraft.admitted_print_close_two_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedCloseFirstDraft.admitted_print_close_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsCrObservedEntryDraft
open FirmwareAdmittedPutCharacterObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual four CPU edges and generic
PutCharacterObserved134 cut the same trace. Full uniform object Observed IH
is applied only to derived resources. All original CR/caller/heap/event post
composition remains; no FirstReturn or raw-to-admitted inverse is used. -/
theorem admitted_print_arguments_cr_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (objectIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer
      (putCharacter registers (BitVec.ofNat 8 13)) outRegisters requests reserve)
    (minimum : 8≤reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (zero : before.regs .si=0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after ∧
    events=(characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
    observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,printerCount,entryCost,printerTail,entryPost,entryPrefix,entryCompatible⟩ :=
    admitted_print_arguments_bounded_until_cr_entry transport resources.code entry zero
      (Nat.le_refl _) excluded initial observed
  have state := print_arguments_cr_entry_resources resources entry zero auxiliary world
  have crResources := state.2
  have crPost := state.1
  have lower : 520≤((printArgumentsCrEntry auxiliary before).regs .sp).toNat := by
    have budget := crResources.lower
    omega
  have crBound : ((printArgumentsCrEntry auxiliary before).regs .sp).toNat≤(before.regs .sp).toNat := by
    simpa only [crPost.registers .sp (by decide) (by decide) (by decide)] using Nat.le_refl (before.regs .sp).toNat
  obtain ⟨characterCount,objectCount,middle,between,characterEvents,objectEvents,
    characterCost,eventPartition,characterRun,characterGuard,objectTail,characterSound,
    characterPost,characterCpu,characterBios,callerFrame,characterCompatible⟩ :=
    admitted_print_put_character_observed_segment transport crResources.code crPost.entry crResources.cs crResources.ss lower
      crResources.upper crResources.context entryCompatible crBound excluded printerTail
  have middleResources := print_character_resources crResources minimum characterPost
  have middleSource : middle.regs .si=encodePtr pointer :=
    (characterPost.registers .si (by decide) (by decide) (by decide)).trans
      (crPost.source.trans source)
  have middlePair : printRegistersOf middle=putCharacter registers (BitVec.ofNat 8 13) := by
    rw [characterPost.pair,crPost.character]
    apply put_character_same_dx (BitVec.ofNat 8 13)
    exact (crPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx pair)
  have objectObserved : AdmittedBiosUntil Protected
      (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      objectCount middle out between after objectEvents := by
    simpa only [characterPost.stack,crPost.registers .sp (by decide) (by decide) (by decide)] using objectTail
  obtain ⟨objectPost,objectSound,heap,objectCpu,objectBios,objectObservation,compatible⟩ :=
    objectIH middle between middleResources characterPost.entry
      middleSource bound middlePair characterCompatible objectCount out after objectEvents objectObserved
  have returned := print_character_object_return crResources.ss crResources.upper minimum characterPost objectPost
  have post : PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after := by
    apply print_arguments_cr_return crPost
    simpa only [crPost.character] using returned
  have eventSound : events=(characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype := by
    rw [eventPartition,characterSound,objectSound]
    simp only [crPost.character,List.map_append]
  have raw := bios_until_raw (admitted_until_erases observed)
  exact ⟨post,eventSound,heap,bios_until_steps (admitted_until_erases observed),raw,
    bios_execution_observed raw,compatible⟩


end SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrObservedDraft.admitted_print_arguments_cr_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedPutCharacterFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedCharacterAvailableDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. ActualCALL167 and restricted
actual151 availability construct a real character return170 parentPREFIX.
No represented name is required: SI may denote a cons pointer. -/
private theorem put_object_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

theorem admitted_print_put_character_available_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps (1+count) before out ∧
      BiosExecution (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintPutCharacterPost context before out world after ∧ Compatible out after := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext := put_object_context rep (registers.2.1 .bx (by decide))
  have outside : OutsideInterpreterWriteFrame before (printAtomCall before) := by
    intro point beyond
    apply print_atom_call_byte_frame entry ss (by omega) upper
    rcases beyond with beforeBoot | afterInterpreter
    · left
      omega
    · right
      omega
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (printAtomCall before) world world [] :=
    .cpu (by omega) ⟨false,print_atom_site_step code .call entry false⟩ outside (.zero _ _)
  have calledCompatible := callPrefix.compatible transport initial
  obtain ⟨count,out,after,childUntil,charPost,cpu,bios,eventSound,compatible⟩ :=
    admitted_print_character_available_first_return (Protected := Protected)
      transport availability calledCode calledIp calledLayout cs calledContext calledCompatible
  have childParent := admitted_child_until_parent_prefix
    (parentHalt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    (fun current hit => by
      change ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat
      rw [registers.1,decrement]
      omega) childUntil
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] :=
    (print_atom_site_execution code .call entry false world).2
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printAtomCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.1 .ax (by decide)]
  have run : BiosExecution (1+count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using bios_execution_append callBios bios
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    rw [charPost.pair,sameAl]
    unfold putCharacter printRegistersOf
    rw [registers.2.1 .dx (by decide)]
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : out.regs .sp=before.regs .sp := by
    rw [charPost.stack,registers.1]
    exact stackCancel
  have output : after.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [charPost.teletype,sameAl]
  have outRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (registers.2.1 reg notSp)
  have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
    intro point protection
    exact print_call_character_byte_frame entry ss lower upper charPost protection
  have post : PrintPutCharacterPost context before out world after :=
    ⟨charPost.returned.trans (print_atom_call_return_word entry),stack,pair,charPost.context,charPost.code,
      charPost.segments.trans registers.2.2.1,
      charPost.direction.trans (congrArg (fun f => f.direction) registers.2.2.2),
      charPost.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2),
      charPost.trap.trans (congrArg (fun f => f.trap) registers.2.2.2),
      outRegisters,bytes,charPost.queue,output⟩
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (1+count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using callPrefix.append_prefix childParent
  exact ⟨count,out,after,wholePrefix,bios_execution_steps run,run,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPutCharacterFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPutCharacterFirstDraft.admitted_print_put_character_available_prefix


namespace SectorLisp.X86.FirmwareAdmittedListHeadObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedListPreludeObservedGenericDraft FirmwareAdmittedPutCharacterObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original parent SAME trace supplies
prelude3 and separator CALL/character frames and suffixes; its actual stop
supplies the recursive CAR cut. Only the original uniform full ObjectObserved
IH is applied to that SAME child. No availability, successful child, raw inverse
or FirstReturn-to-Observed assumption. Original15 outputs plus Compatibility. -/
/-- From ONE actual124 outer trace, derive the real prelude, separator and
first recursive CAR return. Only the all-observed object IH of semantic
induction is used, on resources and a first-return trace derived here. The
original full head post, saved CDR, heap, event/count/world partition and same
remaining outer trace follow; no chosen child endpoint/count is a premise. -/
theorem admitted_print_head_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car cdr : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {before finalOut : State} {world finalAfter : BiosWorld} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (readAl : readByteReg before .al=marker)
    (sameDx : before.regs .dx=registers.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt totalCount before finalOut world finalAfter events) :
    ∃ (headCount remaining : Nat) (headState : State) (headWorld : BiosWorld)
      (headEvents tailEvents : List BiosEvent),
      totalCount=headCount+remaining ∧ events=headEvents++tailEvents ∧
      headEvents=(characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype ∧
      AdmittedBiosUntil Protected halt remaining headState finalOut headWorld finalAfter tailEvents ∧
      ArchitectureCore.Steps headCount before headState ∧
      BiosExecution headCount before headState world headWorld headEvents ∧
      PrintListHeadPost context headReserve headRegisters headRequests (encodePtr cdr)
        before headState world headWorld ∧
      MachineHeap headState semantic.data.heap semantic.data.next ∧ PtrInHeap semantic.data.next cdr ∧ Compatible headState headWorld := by
  have lower : 524≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨afterPreludeCount,preludeCost,afterPrelude,callCode,callHeap,callEntry,callSource,
    savedTail,returnWord,callNat,callCompatible⟩ :=
    admitted_print_list_head_three_observed_suffix transport resources.heap cell resources.code entry
      resources.cs resources.ss (by omega) resources.upper source resources.bx bounded excluded initial observed
  have headFrame := print_list_head_registers before
  have firstOffset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondOffset : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have callLower : 520≤((printListHeadCall before).regs .sp).toNat := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [headFrame.1,secondOffset,firstOffset]
    have upper := resources.upper
    omega
  have callBound : ((printListHeadCall before).regs .sp).toNat≤ceiling := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have bx := headFrame.2.2.1 .bx (by decide) (by decide)
  have calledContext : PrintContextRep context (printListHeadCall before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  obtain ⟨characterCount,afterSeparatorCount,middle,between,separatorEvents,afterSeparatorEvents,
    separatorCost,separatorPartition,characterRun,characterGuarded,afterSeparator,
    separatorEventsSound,separator,separatorCpu,separatorBios,callerWords,separatorCompatible⟩ :=
    admitted_print_put_character_observed_segment transport callCode callEntry resources.cs resources.ss callLower callUpper
      calledContext callCompatible callBound excluded afterPrelude
  have prepared := print_head_resources resources cell entry source headMinimum budget separator
  have pair : printRegistersOf middle=putCharacter registers marker := by
    rw [prepared.2.2.1,readAl]
    apply put_character_same_dx marker
    exact sameDx
  have middleBound : (middle.regs .sp).toNat≤ceiling := by
    rw [separator.stack]
    exact callBound
  have childEndpoint : (middle.regs .sp).toNat<(finalOut.regs .sp).toNat := by
    have stopped := admitted_until_stopped afterSeparator
    have beyond : ceiling<(finalOut.regs .sp).toNat := by
      by_cases within : (finalOut.regs .sp).toNat≤ceiling
      · exact False.elim (excluded finalOut within stopped)
      · omega
    omega
  obtain ⟨childCount,remaining,headState,headWorld,childEvents,tailEvents,
    childCost,childPartition,childRun,childGuarded,remainder⟩ := admitted_until_first_cut
      (childHalt := fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      afterSeparator childEndpoint
  obtain ⟨childPost,childEventsSound,childHeap,childCpu,childBios,childObservation,childCompatible⟩ :=
    headIH middle between prepared.1 separator.entry prepared.2.1 prepared.2.2.2 pair separatorCompatible
      childCount headState headWorld childEvents childRun
  have prefixSound := separatorBios
  rw [separatorEventsSound] at prefixSound
  have childSound := childBios
  rw [childEventsSound] at childSound
  have composed := print_list_head_execution_compose resources.heap cell resources.code entry resources.cs resources.ss
    lower resources.upper source resources.bx headMinimum prefixSound separator childSound childPost
  have sameAl : readByteReg (printListHeadCall before) .al=readByteReg before .al := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [headFrame.2.2.1 .ax (by decide) (by decide)]
  have headEventsSound : separatorEvents++childEvents=
      (characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype := by
    rw [separatorEventsSound,childEventsSound,sameAl,List.map_append]
  have actualHead : BiosExecution ((3+(1+characterCount))+childCount) before headState world headWorld
      (separatorEvents++childEvents) := by
    rw [headEventsSound]
    exact composed.2.1
  refine ⟨(3+(1+characterCount))+childCount,remaining,headState,headWorld,
    separatorEvents++childEvents,tailEvents,by omega,?_,headEventsSound,remainder,
    bios_execution_steps actualHead,actualHead,composed.2.2.1,composed.2.2.2.1,
    (resources.heap.children address car cdr cell).2,childCompatible⟩
  rw [separatorPartition,childPartition,List.append_assoc]


end SectorLisp.X86.FirmwareAdmittedListHeadObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListHeadObservedCurrentDraft.admitted_print_head_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedDottedCharacterObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedListTailObservedCurrentDraft FirmwareAdmittedPutCharacterObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. RealMOV140/CALL142 and actual
CALL167/Character segment are extracted from the SAME parent trace. Full
original dotted-character post and heap/world/event partition remain. -/
private theorem dotted_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- The same actual140 outer trace executes MOV249/CALL142. Initial
resources derive167, saved145, SI preservation and heap/code; no selected
dotted atom output, callee result or branch target is assumed. -/
theorem admitted_print_dotted_bounded_until_prelude
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {heap : Heap} {next : Nat}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (printDottedCall before) out world after events ∧
      RuntimeCodeLoaded (printDottedCall before) ∧ MachineHeap (printDottedCall before) heap next ∧
      (printDottedCall before).ip=167 ∧ (printDottedCall before).regs .si=before.regs .si ∧
      readByteReg (printDottedCall before) .al=BitVec.ofNat 8 249 ∧
      loadWord (printDottedCall before) .ss ((printDottedCall before).regs .sp)=145 ∧
      ArchitectureCore.Steps 2 before (printDottedCall before) ∧
      BiosExecution 2 before (printDottedCall before) world world [] ∧ Compatible (printDottedCall before) world := by
  obtain ⟨moveAuxiliary,moveCount,moveCost,moveTail,moveCompatible⟩ :=
    admitted_print_list_until_cpu_head transport code .dot entry (excluded before bounded) initial observed
  change AdmittedBiosUntil Protected halt moveCount (printDottedMove before) out world after events at moveTail
  have moveCode : RuntimeCodeLoaded (printDottedMove before) := code
  have moveIp : (printDottedMove before).ip=142 := by
    change before.ip+2=142
    rw [entry]
    rfl
  have moveSp : (printDottedMove before).regs .sp=before.regs .sp := rfl
  obtain ⟨callAuxiliary,remaining,callCost,tail,compatible⟩ :=
    admitted_print_list_until_cpu_head transport moveCode .callTail moveIp
      (excluded _ (by simpa only [moveSp] using bounded)) moveCompatible moveTail
  change AdmittedBiosUntil Protected halt remaining (printDottedCall before) out world after events at tail
  have prelude := print_dotted_prelude_execution heapRep code entry cs ss lower upper world
  exact ⟨remaining,by omega,tail,prelude.2.2.1,prelude.2.2.2.1,
    prelude.2.2.2.2.1,prelude.2.2.2.2.2.1,prelude.2.2.2.2.2.2.1,
    prelude.2.2.2.2.2.2.2,prelude.1,prelude.2.1,compatible⟩

/-- Extract the actual dotted separator segment from ONE outer first-return
trace: real MOV249/CALL142/CALL167/PutChar/firmware/RET. The original complete
dotted-character post, saved145, heap, actual counts/world/events and same
remaining170 trace follow without a supplied name or successful atom result. -/
theorem admitted_print_dotted_character_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {events : List BiosEvent} {heap : Heap} {nextAddress : Nat}
    (heapRep : MachineHeap before heap nextAddress) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt totalCount before finalOut world finalAfter events) :
    ∃ (firstCount remaining : Nat) (middle : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      totalCount=firstCount+remaining ∧ events=characterEvents++tailEvents ∧
      characterEvents=(characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype ∧
      AdmittedBiosUntil Protected halt remaining middle finalOut next finalAfter tailEvents ∧
      ArchitectureCore.Steps firstCount before middle ∧
      BiosExecution firstCount before middle world next characterEvents ∧
      PrintDottedCharacterPost context before middle world next ∧ MachineHeap middle heap nextAddress ∧ Compatible middle next := by
  obtain ⟨afterPreludeCount,preludeCost,afterPrelude,callCode,callHeap,callEntry,callSource,
    callCharacter,callReturn,preludeCpu,preludeBios,callCompatible⟩ :=
    admitted_print_dotted_bounded_until_prelude transport heapRep code entry cs ss (by omega) upper bounded excluded initial observed
  have registers := print_dotted_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLower : 520≤((printDottedCall before).regs .sp).toNat := by
    rw [registers.1,decrement]
    omega
  have calledUpper : ((printDottedCall before).regs .sp).toNat+1<32768 := by
    rw [registers.1,decrement]
    omega
  have calledBound : ((printDottedCall before).regs .sp).toNat≤ceiling := by
    rw [registers.1,decrement]
    omega
  have calledContext := dotted_context rep (registers.2.2.1 .bx (by decide) (by decide))
  obtain ⟨characterCount,remaining,middle,next,characterEvents,tailEvents,
    characterCost,eventPartition,characterRun,characterGuarded,remainder,eventSound,
    post,characterCpu,characterBios,callerWords,compatible⟩ :=
    admitted_print_put_character_observed_segment transport callCode callEntry cs ss calledLower calledUpper
      calledContext callCompatible calledBound excluded afterPrelude
  have run : BiosExecution (2+(1+characterCount)) before middle world next characterEvents := by
    simpa only [List.nil_append] using bios_execution_append preludeBios characterBios
  have pair : printRegistersOf middle=putCharacter (printRegistersOf before) (BitVec.ofNat 8 249) := by
    rw [post.pair,print_dotted_character]
    unfold putCharacter printRegistersOf
    rw [registers.2.2.1 .dx (by decide) (by decide)]
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → middle.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (post.registers reg notAx notDx notSp).trans (registers.2.2.1 reg notAx notSp)
  have result : PrintDottedCharacterPost context before middle world next :=
    ⟨post.entry,post.stack.trans registers.1,frame .si (by decide) (by decide) (by decide),
      print_dotted_character_return_word entry ss lower upper post,pair,post.context,post.code,
      post.segments.trans registers.2.2.2.1,
      post.direction.trans (congrArg (fun f => f.direction) registers.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) registers.2.2.2.2),frame,
      fun point protection => print_dotted_character_bytes entry ss lower upper post protection,
      post.queue,by rw [post.teletype,print_dotted_character]⟩
  have eventsSound : characterEvents=
      (characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype := by
    simpa only [print_dotted_character] using eventSound
  exact ⟨2+(1+characterCount),remaining,middle,next,characterEvents,tailEvents,by omega,eventPartition,
    eventsSound,remainder,bios_execution_steps run,run,result,print_put_character_heap callHeap post calledUpper,compatible⟩


end SectorLisp.X86.FirmwareAdmittedDottedCharacterObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedCharacterObservedCurrentDraft.admitted_print_dotted_character_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedNameObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEmptyNameObservedDraft FirmwareAdmittedNameHeadObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Finite structural induction on the
original represented list; empty34 and sameHead183 retain exact observed
suffix/world/events. SameSP rewrites retarget only identical parent ceiling.
All original PrintNamePost fields and resource bounds remain unchanged.
No raw-to-SAME inverse, availability or constructiveFirstReturn is claimed. -/

/-- Every actual complete name-loop first-SP-return refines the represented
byte-list name. Induction uses the same observed remaining trace after each
real head iteration; actual admitted compatibility is carried, while no selected
firmware, successful callee result, output or instruction count is assumed.
The complete caller/stack/source/AX/DX/frame post and ordered BIOS events are
derived for the actual endpoint and actual world. -/
theorem admitted_print_name_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (name : List Byte) {context : PrintContext} :
    ∀ {before out : State} {world after : BiosWorld} {offset count : Nat}
      {events : List BiosEvent},
      RuntimeCodeLoaded before → before.ip=174 →
      before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.segments .ss=0x7c0 →
      before.flags.direction=false → 520≤(before.regs .sp).toNat →
      (before.regs .sp).toNat+1<32768 → PrintContextRep context before →
      SymbolName before offset name → before.regs .si=BitVec.ofNat 16 offset →
      offset+name.length<(before.regs .sp).toNat-8 →
      Compatible before world →
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintNamePost context name before out world after ∧
      events=(nameRequests context name).map BiosEvent.teletype ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after ∧ Compatible out after := by
  induction name with
  | nil =>
    intro before out world after offset count events code entry cs ds ss direction lower upper
      rep represented source separate initial observed
    obtain ⟨auxiliary,exactCount,actualOut,eventsEmpty,post,cpu,bios,observation,compatible⟩ :=
      admitted_print_name_empty_observed_first_return (Protected := Protected)
        transport code entry direction upper rep represented source initial observed
    exact ⟨post,by simpa only [nameRequests,List.flatMap_nil,List.map_nil] using eventsEmpty,
      cpu,bios,observation,compatible⟩
  | cons byte rest ih =>
    intro before out world after offset count events code entry cs ds ss direction lower upper
      rep represented source separate initial observed
    obtain ⟨headCount,remaining,middle,middleWorld,headEvents,tailEvents,countPartition,eventPartition,
      headEventsSound,remainingRun,headCpu,headBios,headPost,wholeName,tailName,tailSource,headQueue,headOutput,headCompatible⟩ :=
      admitted_print_name_head_observed_segment (Protected := Protected)
        transport code entry cs ds ss direction lower upper rep represented source separate initial observed
    have middleCS : middle.segments .cs=0x7c0 := (congrFun headPost.segments .cs).trans cs
    have middleDS : middle.segments .ds=0x7c0 := (congrFun headPost.segments .ds).trans ds
    have middleSS : middle.segments .ss=0x7c0 := (congrFun headPost.segments .ss).trans ss
    have middleDirection : middle.flags.direction=false := headPost.direction.trans direction
    have tailSeparate : offset+1+rest.length<(middle.regs .sp).toNat-8 := by
      rw [headPost.stack]
      simp only [List.length_cons] at separate
      omega
    have tailRun : AdmittedBiosUntil Protected
        (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle out middleWorld after tailEvents := by
      simpa only [headPost.stack] using remainingRun
    obtain ⟨tailPost,tailEventsSound,tailCpu,tailBios,tailObserved,tailCompatible⟩ :=
      ih (before := middle) (out := out) (world := middleWorld) (after := after)
        (offset := offset+1) (count := remaining) (events := tailEvents)
        headPost.code headPost.entry middleCS middleDS middleSS middleDirection
        (by rw [headPost.stack]; exact lower) (by rw [headPost.stack]; exact upper)
        headPost.context tailName tailSource tailSeparate headCompatible tailRun
    have saved : loadWord middle .ss (before.regs .sp)=loadWord before .ss (before.regs .sp) :=
      print_name_caller_word headPost.segments ss headPost.bytes (Nat.le_refl _) upper
    have returned : out.ip=loadWord before .ss (before.regs .sp) := by
      rw [tailPost.returned,headPost.stack]
      exact saved
    have stack : out.regs .sp=before.regs .sp+2 := by
      rw [tailPost.stack,headPost.stack]
    have widths : (1 : Word)+BitVec.ofNat 16 (rest.length+1)=
        BitVec.ofNat 16 ((byte::rest).length+1) := by
      change BitVec.ofNat 16 1+BitVec.ofNat 16 (rest.length+1)= _
      rw [BitVec.ofNat_add_ofNat]
      congr 1
      simp only [List.length_cons]
      omega
    have sourceOut : out.regs .si=before.regs .si+BitVec.ofNat 16 ((byte::rest).length+1) := by
      rw [tailPost.source,headPost.source,BitVec.add_assoc,widths]
    have pair : printRegistersOf out=nameRegisters (byte::rest) (printRegistersOf before) := by
      simpa only [nameRegisters,headPost.pair] using tailPost.pair
    have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
      intro reg notAx notDx notSi notSp
      exact (tailPost.registers reg notAx notDx notSi notSp).trans
        (headPost.registers reg notAx notDx notSi notSp)
    have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
      intro point protection
      exact (tailPost.bytes point (print_name_protection_transport headPost.stack protection)).trans
        (headPost.bytes point protection)
    have output : after.teletype=world.teletype++nameRequests context (byte::rest) := by
      rw [tailPost.teletype,headOutput]
      simp only [nameRequests,List.flatMap_cons,List.append_assoc]
    have post : PrintNamePost context (byte::rest) before out world after :=
      ⟨returned,stack,sourceOut,pair,tailPost.context,tailPost.code,
        tailPost.segments.trans headPost.segments,tailPost.direction.trans headPost.direction,
        tailPost.interrupt.trans headPost.interrupt,tailPost.trap.trans headPost.trap,
        registers,bytes,tailPost.queue.trans headQueue,output⟩
    have eventsSound : events=(nameRequests context (byte::rest)).map BiosEvent.teletype := by
      rw [eventPartition,headEventsSound,tailEventsSound]
      simp only [nameRequests,List.flatMap_cons,List.map_append]
    have raw := bios_until_raw (admitted_until_erases observed)
    exact ⟨post,eventsSound,bios_until_steps (admitted_until_erases observed),raw,
      bios_execution_observed raw,tailCompatible⟩


end SectorLisp.X86.FirmwareAdmittedNameObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameObservedDraft.admitted_print_name_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedNameHeadFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedNameBytePrefixDraft FirmwareAdmittedNameCallFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Independent availability is an
explicit environment input. All byte/CALL/character/pointer edges are genuinely
constructed; no successful observed trace is supplied or inverted. -/
private theorem name_head_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

theorem admitted_print_name_head_first_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {byte : Byte} {rest : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (name : SymbolName before offset (byte::rest))
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+(byte::rest).length<(before.regs .sp).toNat-8)
    (initial : Compatible before world) :
    ∃ characterCount middle next,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (characterCount+6) before middle world next ((characterRequests context byte).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps (characterCount+6) before middle ∧
      BiosExecution (characterCount+6) before middle world next ((characterRequests context byte).map BiosEvent.teletype) ∧
      PrintNameHeadPost context before middle byte ∧ SymbolName middle offset (byte::rest) ∧
      SymbolName middle (offset+1) rest ∧ middle.regs .si=BitVec.ofNat 16 (offset+1) ∧
      next.keys=world.keys ∧ next.teletype=world.teletype++characterRequests context byte ∧
      Compatible middle next := by
  have head := print_symbol_name_head name source
  have nonzero : byte ≠ 0 := name.nonzero byte (by simp)
  obtain ⟨bytePrefix,byteCode,bytePost⟩ := admitted_name_byte_three_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat)
      world code entry direction false (Nat.le_refl _)
  have bytes := print_atom_byte_execution code entry direction false world
  have byteEntry : (printAtomByte false before).ip=167 := by
    rw [bytePost.entry,head,if_neg nonzero]
  have byteStack : (printAtomByte false before).regs .sp=before.regs .sp :=
    bytePost.registers .sp (by decide) (by decide)
  have byteCS : (printAtomByte false before).segments .cs=0x7c0 :=
    (congrFun bytePost.segments .cs).trans cs
  have byteDS : (printAtomByte false before).segments .ds=0x7c0 :=
    (congrFun bytePost.segments .ds).trans ds
  have byteSS : (printAtomByte false before).segments .ss=0x7c0 :=
    (congrFun bytePost.segments .ss).trans ss
  have byteContext := name_head_context rep (bytePost.registers .bx (by decide) (by decide))
  have byteName := print_byte_name name bytePost
  have byteCompatible := AdmittedBiosPrefix.compatible transport bytePrefix initial
  obtain ⟨count,callOut,after,callPrefix,callCpu,callBios,returnIp,returnStack,callName,charPost,caller,callCompatible⟩ :=
    admitted_name_call_character_prefix (Protected := Protected) transport availability
      bytePost.code byteEntry byteCS byteDS byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper)
      byteContext byteName (by rw [byteStack]; exact separate) byteCompatible
  have callRegisters := print_atom_call_registers (printAtomByte false before)
  have callSource : callOut.regs .si=before.regs .si+1 :=
    ((charPost.registers .si (by decide) (by decide) (by decide)).trans
      (callRegisters.2.1 .si (by decide))).trans bytePost.source
  have callSourceWord : callOut.regs .si=BitVec.ofNat 16 (offset+1) := by
    rw [callSource,source]
    change BitVec.ofNat 16 offset+BitVec.ofNat 16 1=BitVec.ofNat 16 (offset+1)
    rw [BitVec.ofNat_add_ofNat]
  have sourceBound : (callOut.regs .si).toNat<32768 := by
    rw [callSourceWord]
    simp only [BitVec.toNat_ofNat]
    have bound := name.bound
    simp only [List.length_cons] at bound
    omega
  have callStack : callOut.regs .sp=before.regs .sp := returnStack.trans byteStack
  obtain ⟨pointerFirst,testCode,testSp⟩ := admitted_name_cpu_one_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat)
      after charPost.code .pointerTest returnIp (by decide) (by decide) false
      (by simpa only [callStack] using Nat.le_refl (before.regs .sp).toNat)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 callOut (printPointerTest false callOut) after after [] at pointerFirst
  change RuntimeCodeLoaded (printPointerTest false callOut) at testCode
  change (printPointerTest false callOut).regs .sp=callOut.regs .sp at testSp
  have testIp : (printPointerTest false callOut).ip=172 := by
    change callOut.ip+2=172
    rw [returnIp]
    rfl
  obtain ⟨pointerSecond,pointerCode,pointerSp⟩ := admitted_name_cpu_one_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat)
      after testCode .listBranch testIp (by decide) (by decide) false
      (by simpa only [testSp,callStack] using Nat.le_refl (before.regs .sp).toNat)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 (printPointerTest false callOut) (printPointerDispatch false callOut) after after [] at pointerSecond
  have pointerPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      2 callOut (printPointerDispatch false callOut) after after [] := by
    simpa only [List.nil_append] using pointerFirst.append_prefix pointerSecond
  have pointerCompatible := AdmittedBiosPrefix.compatible transport pointerPrefix callCompatible
  have pointer := print_pointer_dispatch_execution charPost.code returnIp false after
  have frame := pointer.2.2
  have nextIp := print_pointer_dispatch_ip false returnIp sourceBound
  have calledAl : readByteReg (printAtomCall (printAtomByte false before)) .al=byte := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [callRegisters.2.1 .ax (by decide)]
    exact bytePost.character.trans head
  have pairCall : printRegistersOf callOut=putCharacter (printRegistersOf before) byte := by
    rw [charPost.pair,calledAl]
    unfold putCharacter printRegistersOf
    rw [callRegisters.2.1 .dx (by decide),bytePost.registers .dx (by decide) (by decide)]
  have pairNext : printRegistersOf (printPointerDispatch false callOut)=
      putCharacter (printRegistersOf before) byte := by
    unfold printRegistersOf
    rw [frame.registers]
    exact pairCall
  have sameByteAl : readByteReg (printAtomByte false before) .al=byte := bytePost.character.trans head
  have callRun : BiosExecution (1+count) (printAtomByte false before) callOut world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [sameByteAl] using callBios
  have run : BiosExecution (count+6) before (printPointerDispatch false callOut) world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      bios_execution_append bytes.2.1 (bios_execution_append callRun pointer.1)
  have nextStack : (printPointerDispatch false callOut).regs .sp=before.regs .sp :=
    ((congrFun frame.registers .sp).trans returnStack).trans byteStack
  have nextSource : (printPointerDispatch false callOut).regs .si=before.regs .si+1 :=
    (congrFun frame.registers .si).trans callSource
  have nextSegments : (printPointerDispatch false callOut).segments=before.segments :=
    ((frame.segments.trans charPost.segments).trans callRegisters.2.2.1).trans bytePost.segments
  have nextDirection : (printPointerDispatch false callOut).flags.direction=before.flags.direction :=
    ((frame.direction.trans charPost.direction).trans
      (congrArg (fun f => f.direction) callRegisters.2.2.2)).trans bytePost.direction
  have nextInterrupt : (printPointerDispatch false callOut).flags.interrupt=before.flags.interrupt :=
    ((frame.interrupt.trans charPost.interrupt).trans
      (congrArg (fun f => f.interrupt) callRegisters.2.2.2)).trans bytePost.interrupt
  have nextTrap : (printPointerDispatch false callOut).flags.trap=before.flags.trap :=
    ((frame.trap.trans charPost.trap).trans
      (congrArg (fun f => f.trap) callRegisters.2.2.2)).trans bytePost.trap
  have nextRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp →
      (printPointerDispatch false callOut).regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (((congrFun frame.registers reg).trans (charPost.registers reg notAx notDx notSp)).trans
      (callRegisters.2.1 reg notSp)).trans (bytePost.registers reg notAx notSi)
  have nextBytes : ∀ point, PrintNameBootProtected before point →
      (printPointerDispatch false callOut).memory point=before.memory point := by
    intro point protection
    rw [frame.memory]
    have shifted : PrintNameBootProtected (printAtomByte false before) point :=
      print_name_protection_transport byteStack protection
    exact (print_call_character_byte_frame byteEntry byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper) charPost shifted).trans
      (congrFun bytePost.memory point)
  have nextContext : PrintContextRep context (printPointerDispatch false callOut) :=
    name_head_context rep (nextRegisters .bx (by decide) (by decide) (by decide) (by decide))
  have post : PrintNameHeadPost context before (printPointerDispatch false callOut) byte :=
    ⟨nextIp,pointer.2.1,nextStack,nextSource,pairNext,nextContext,nextSegments,
      nextDirection,nextInterrupt,nextTrap,nextRegisters,nextBytes⟩
  have nextName := print_control_name callName frame
  have nextSourceWord : (printPointerDispatch false callOut).regs .si=BitVec.ofNat 16 (offset+1) :=
    (congrFun frame.registers .si).trans callSourceWord
  have output : after.teletype=world.teletype++characterRequests context byte := by
    rw [charPost.teletype,calledAl]
  have sameCallPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (1+count) (printAtomByte false before) callOut world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [byteStack,sameByteAl] using callPrefix
  have actualHead : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (count+6) before (printPointerDispatch false callOut) world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      (bytePrefix.append_prefix sameCallPrefix).append_prefix pointerPrefix
  exact ⟨count,printPointerDispatch false callOut,after,actualHead,bios_execution_steps run,run,
    post,nextName,print_symbol_name_tail nextName,nextSourceWord,charPost.queue,output,pointerCompatible⟩

end SectorLisp.X86.FirmwareAdmittedNameHeadFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameHeadFirstDraft.admitted_print_name_head_first_prefix


namespace SectorLisp.X86.FirmwareAdmittedDottedCharacterCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPutCharacterFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real140MOV/142CALL and generic
167character actualPrefix construct170 withsaved145. Restrictedactual151availability
is external; no successfulname/objecttrace or assumedendpoint is supplied. -/
private theorem dotted_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

theorem admitted_print_dotted_character_available_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next : Nat}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) (rep : PrintContextRep context before)
    (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) ∧
      PrintDottedCharacterPost context before out world after ∧ MachineHeap out heap next ∧ Compatible out after := by
  have prelude := print_dotted_prelude_execution heapRep code entry cs ss (by omega) upper world
  have registers := print_dotted_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLower : 520≤((printDottedCall before).regs .sp).toNat := by
    rw [registers.1,decrement]
    omega
  have calledUpper : ((printDottedCall before).regs .sp).toNat+1<32768 := by
    rw [registers.1,decrement]
    omega
  have moveIp : (printDottedMove before).ip=142 := by
    change before.ip+2=142
    rw [entry]
    rfl
  have moveCode : RuntimeCodeLoaded (printDottedMove before) := code
  have moveSp : (printDottedMove before).regs .sp=before.regs .sp := rfl
  have moveFrame : OutsideInterpreterWriteFrame before (printDottedMove before) := by
    intro point protection
    rfl
  have callFrame : OutsideInterpreterWriteFrame (printDottedMove before) (printDottedCall before) := by
    intro point beyond
    change (printDottedCall before).memory point=before.memory point
    apply print_dotted_byte_frame entry ss (by omega) upper
    rcases beyond with low | high
    · left
      omega
    · right
      omega
  have preludePrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (printDottedCall before) world world [] :=
    .cpu (by omega) ⟨false,print_list_site_step code .dot entry false⟩ moveFrame
      (.cpu (by change ¬(before.regs .sp).toNat<((printDottedMove before).regs .sp).toNat; rw [moveSp]; omega)
        ⟨false,print_list_site_step moveCode .callTail moveIp false⟩ callFrame (.zero _ _))
  have calledContext := dotted_context rep (registers.2.2.1 .bx (by decide) (by decide))
  obtain ⟨count,out,after,characterPrefix,cpu,bios,post,compatible⟩ :=
    admitted_print_put_character_available_prefix (Protected := Protected) transport availability
      prelude.2.2.1 prelude.2.2.2.2.1 cs ss calledLower calledUpper calledContext
      (preludePrefix.compatible transport initial)
  have run : BiosExecution (2+(1+count)) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,print_dotted_character] using bios_execution_append prelude.2.1 bios
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (BitVec.ofNat 8 249) := by
    rw [post.pair,print_dotted_character]
    unfold putCharacter printRegistersOf
    rw [registers.2.2.1 .dx (by decide) (by decide)]
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (post.registers reg notAx notDx notSp).trans (registers.2.2.1 reg notAx notSp)
  have result : PrintDottedCharacterPost context before out world after :=
    ⟨post.entry,post.stack.trans registers.1,frame .si (by decide) (by decide) (by decide),
      print_dotted_character_return_word entry ss lower upper post,pair,post.context,post.code,
      post.segments.trans registers.2.2.2.1,
      post.direction.trans (congrArg (fun f => f.direction) registers.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) registers.2.2.2.2),frame,
      fun point protection => print_dotted_character_bytes entry ss lower upper post protection,
      post.queue,by rw [post.teletype,print_dotted_character]⟩
  have parentCharacter := characterPrefix.weaken_stack_ceiling
    (parentCeiling := (before.regs .sp).toNat)
    (by rw [registers.1,decrement]; omega)
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (2+(1+count)) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,print_dotted_character] using preludePrefix.append_prefix parentCharacter
  exact ⟨2+(1+count),out,after,whole,bios_execution_steps run,run,result,
    print_put_character_heap prelude.2.2.2.1 post calledUpper,compatible⟩

end SectorLisp.X86.FirmwareAdmittedDottedCharacterCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedCharacterCurrentDraft.admitted_print_dotted_character_available_prefix


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsCrEntryDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPutCharacterFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The original zero marker branch
constructs its four CPU edges, genuine CR/LF character actualPrefix and full object
return. Only the original semantic object IH and independent firmware profile
are used. The minimum8 reserve is supplied by PrintObjectBudget. -/
theorem admitted_print_arguments_cr_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} {before : State} {world : BiosWorld}
    (objectIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names
      pointer (putCharacter registers (BitVec.ofNat 8 13)) outRegisters requests reserve)
    (minimum : 8≤reserve) (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (zero : before.regs .si=0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (auxiliary : Bool) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters
        (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) ∧
      observeBiosEvents world ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype)=some after ∧
      Compatible out after := by
  obtain ⟨entryActual,entryPost,entryCompatible⟩ :=
    admitted_print_arguments_cr_entry_four_prefix transport resources.code entry zero auxiliary
      (Nat.le_refl _) initial
  obtain ⟨crPost,crResources⟩ := print_arguments_cr_entry_resources resources entry zero auxiliary world
  have lower : 520≤((printArgumentsCrEntry auxiliary before).regs .sp).toNat := by
    have available := crResources.lower
    omega
  obtain ⟨characterCount,middle,between,characterActual,charCpu,charBios,character,characterCompatible⟩ :=
    admitted_print_put_character_available_prefix transport availability crResources.code crPost.entry
      crResources.cs crResources.ss lower crResources.upper crResources.context entryCompatible
  have middleResources := print_character_resources crResources minimum character
  have middleSource : middle.regs .si=encodePtr pointer :=
    (character.registers .si (by decide) (by decide) (by decide)).trans (crPost.source.trans source)
  have middlePair : printRegistersOf middle=putCharacter registers (BitVec.ofNat 8 13) := by
    rw [character.pair,crPost.character]
    apply put_character_same_dx (BitVec.ofNat 8 13)
    exact (crPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx pair)
  obtain ⟨objectCount,out,after,objectActual,objectPost,heap,objectCpu,objectBios,objectObserved,compatible⟩ :=
    objectIH middle between middleResources character.entry middleSource bound middlePair characterCompatible
  have parentCharacter : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (1+characterCount) (printArgumentsCrEntry auxiliary before) middle world between
      ((characterRequests context (readByteReg (printArgumentsCrEntry auxiliary before) .al)).map BiosEvent.teletype) := by
    simpa only [crPost.registers .sp (by decide) (by decide) (by decide)] using characterActual
  have parentObject : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      objectCount middle out between after (requests.map BiosEvent.teletype) := by
    simpa only [character.stack,crPost.registers .sp (by decide) (by decide) (by decide)] using objectActual
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (4+(1+characterCount)+objectCount) before out world after
      ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) := by
    simpa only [List.nil_append,List.map_append,crPost.character] using
      (entryActual.append_prefix parentCharacter).append_until parentObject
  have returned := print_character_object_return crResources.ss crResources.upper minimum character objectPost
  have post : PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after := by
    apply print_arguments_cr_return crPost
    simpa only [crPost.character] using returned
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨4+(1+characterCount)+objectCount,out,after,whole,post,heap,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCrFirstDraft.admitted_print_arguments_cr_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsGoalsDraft
open FirmwareAdmittedPrintArgumentsNonemptyObservedDraft FirmwareAdmittedPrintArgumentsCrObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both original PrintArgumentsBudget
branches use the same observed machine trace. The full uniform semantic object
Observed refinement is still an explicit dependency; the actual object/list
Observed mutual proof must discharge it before the full printer is closed. -/
theorem admitted_print_arguments_observed_of_object_refinement
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    (objectRefinement : ∀ pointer registers outRegisters requests reserve,
      PrintObjectBudget context semantic names pointer registers outRegisters requests reserve →
      AdmittedPrintObjectObservedGoal Compatible Protected context semantic names
        pointer registers outRegisters requests reserve)
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    AdmittedPrintArgumentsObservedGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve := by
  intro before world resources entry marker source argumentsBound firstBound pair initial count out after events observed
  cases meaning with
  | empty object =>
    have zero : before.regs .si=0 := marker
    exact admitted_print_arguments_cr_observed_first_return transport
      (objectRefinement _ _ _ _ _ object) (print_object_budget_lower object)
      resources entry zero source firstBound pair initial observed
  | nonempty nonzero object =>
    have rawNonzero : before.regs .si≠0 := by
      intro zero
      have same : encodePtr arguments=encodePtr (.atom 0) := marker.symm.trans zero
      exact nonzero (encodePtr_injective resources.heap.capacity argumentsBound
        (by change 0<32768; decide) same)
    exact admitted_print_arguments_nonempty_observed_first_return transport
      (objectRefinement _ _ _ _ _ object) resources entry rawNonzero source firstBound pair initial observed

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsObservedCurrentDraft.admitted_print_arguments_observed_of_object_refinement


namespace SectorLisp.X86.FirmwareAdmittedListHeadFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedListPreludeFirstDraft FirmwareAdmittedPutCharacterFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Uniform semantic object IH supplies
its own actual first return at derived resources; no successful child endpoint
or count is a premise. Restricted actual151 availability remains external. -/
theorem admitted_print_list_head_available_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car cdr : Ptr}
    {outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {before : State} {world : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve) (initial : Compatible before world)
    (headIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car
      (putCharacter (printRegistersOf before) (readByteReg before .al)) outRegisters requests headReserve) :
    ∃ count out after,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (readByteReg before .al)++requests).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)++requests).map BiosEvent.teletype) ∧
      PrintListHeadPost context headReserve outRegisters requests (encodePtr cdr) before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ Compatible out after := by
  have lower : 524≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨preludePrefix,preludeCpu,preludeBios,calledCode,calledHeap,calledIp,calledHead,
    calledTail,calledReturn,calledNat⟩ := admitted_print_list_head_three_prefix
      (Protected := Protected) (ceiling := (before.regs .sp).toNat) world resources.heap cell
        resources.code entry resources.cs resources.ss (by omega) resources.upper source resources.bx (Nat.le_refl _)
  have registers := print_list_head_registers before
  have calledContext : PrintContextRep context (printListHeadCall before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,registers.2.2.1 .bx (by decide) (by decide)] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,registers.2.2.1 .bx (by decide) (by decide)] using resources.context.color
  obtain ⟨charCount,middle,between,markerPrefix,markerCpu,markerBios,separator,markerCompatible⟩ :=
    admitted_print_put_character_available_prefix (Protected := Protected) transport availability
      calledCode calledIp ((congrFun registers.2.2.2.1 .cs).trans resources.cs)
      ((congrFun registers.2.2.2.1 .ss).trans resources.ss)
      (by rw [calledNat]; omega) (by rw [calledNat]; have original:=resources.upper; omega)
      calledContext (preludePrefix.compatible transport initial)
  obtain ⟨childResources,childSource,childRegisters,childBound⟩ :=
    print_head_resources resources cell entry source headMinimum budget separator
  obtain ⟨childCount,out,after,childUntil,childPost,childHeap,childCpu,childBios,childObserved,compatible⟩ :=
    headIH middle between childResources separator.entry childSource childBound childRegisters markerCompatible
  have middleNat : (middle.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [separator.stack,calledNat]
  have parentMarker : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (1+charCount) (printListHeadCall before) middle world between
      ((characterRequests context (readByteReg (printListHeadCall before) .al)).map BiosEvent.teletype) := by
    -- Raise the stack ceiling without changing any CPU/service witness.
    exact markerPrefix.weaken_stack_ceiling (by rw [calledNat]; omega)
  have parentChild := admitted_child_until_parent_prefix
    (parentHalt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    (fun current hit => by rw [middleNat]; omega) childUntil
  have sameAl : readByteReg (printListHeadCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printListHeadCall before).regs .ax).toNat/1)=BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      ((3+(1+charCount))+childCount) before out world after
      ((characterRequests context (readByteReg before .al)++requests).map BiosEvent.teletype) := by
    simpa only [List.nil_append,List.map_append,sameAl] using
      (preludePrefix.append_prefix parentMarker).append_prefix parentChild
  obtain ⟨cpu,bios,post,heap,head⟩ := print_list_head_execution_compose resources.heap cell resources.code entry
    resources.cs resources.ss lower resources.upper source resources.bx headMinimum
    markerBios separator childBios childPost
  exact ⟨(3+(1+charCount))+childCount,out,after,whole,cpu,bios,post,heap,compatible⟩

end SectorLisp.X86.FirmwareAdmittedListHeadFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListHeadFirstDraft.admitted_print_list_head_available_prefix


namespace SectorLisp.X86.FirmwareAdmittedProperListObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedListHeadObservedCurrentDraft FirmwareAdmittedListTailObservedCurrentDraft FirmwareAdmittedCloseObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original same admitted trace supplies
actual head/tail/closing or recursive tail. Uniform full Observed semantic IHs
receive derived resources and the SAME child, never a raw child or FirstReturn.
Original full parent posts/world/events/models and compatibility are retained. -/
/-- Every actual124 NIL-tail first return is decomposed into its real head,
five actual saved-CDR tail instructions and actual closing firmware return.
The all-observed head object IH is applied only to the actual child trace and
derived resources. Full original return/heap/byte/caller/raw-register posts
and semantic events follow from ONE observed run, with no selected head or
closing output/count/AF/witness as a premise. -/
theorem admitted_print_list_nil_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car : Ptr} {marker : Byte}
    {initialRegisters registers : PrintRegisters} {headRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.atom 0)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names car (putCharacter initialRegisters marker)
      registers headRequests headReserve)
    (initial : Compatible origin world)
    (observed : AdmittedBiosUntil Protected (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve (putCharacter registers (BitVec.ofNat 8 41))
      (properListRequests context marker headRequests) origin out world after ∧
    events=(properListRequests context marker headRequests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count origin out ∧ BiosExecution count origin out world after events ∧ observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(origin.regs .sp).toNat →
      ¬((origin.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨headCount,tailCount,middle,between,headEvents,tailEvents,
    headCost,eventPartition,headEventsSound,afterHead,headCpu,headBios,head,headHeap,tailBound,headCompatible⟩ :=
    admitted_print_head_observed_segment transport resources cell entry source readAl sameDx headMinimum budget headIH
      (Nat.le_refl _) excluded initial observed
  have originLower : 524≤(origin.regs .sp).toNat := by
    have lower := resources.lower
    omega
  have decremented : (origin.regs .sp-2).toNat=(origin.regs .sp).toNat-2 :=
    word_decrement_toNat (origin.regs .sp) 2 (by omega)
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [head.stack,decremented]
    have upper := resources.upper
    omega
  have middleBound : (middle.regs .sp).toNat+2≤(origin.regs .sp).toNat := by
    rw [head.stack,decremented]
    omega
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.atom 0) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,closeCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios,tailCompatible⟩ :=
    admitted_print_list_bounded_until_typed transport head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored headCompatible afterHead
  have nilBound : PtrInHeap semantic.data.next (.atom 0) := tailBound
  have dispatch := print_tail_resources_execution resources head headHeap nilBound headMinimum budget tailAuxiliary
  have closingResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have closingStack := dispatch.2.2.2.2.2.1
  have closingEntry : (printListTailState tailAuxiliary middle (.atom 0)).ip=145 := by
    simpa only [printListTailTarget,if_pos (show (0 : Nat)=0 from rfl),ite_true] using tailTarget
  have closingLower : 518≤((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat := by
    have original := closingResources.lower
    omega
  have closingObserved : AdmittedBiosUntil Protected
      (fun current => ((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat<(current.regs .sp).toNat)
      closeCount (printListTailState tailAuxiliary middle (.atom 0)) out between after tailEvents := by
    simpa only [closingStack] using afterTail
  obtain ⟨close,closeEventsSound,closeCpu,closeBios,closeObserved,compatible⟩ :=
    admitted_print_list_close_observed_first_return transport closingResources.code closingEntry
      closingResources.cs closingResources.ss closingLower closingResources.upper closingResources.context tailCompatible closingObserved
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have closeProtected : PutCharBootProtected (printListTailState tailAuxiliary middle (.atom 0)) point := by
      unfold PutCharBootProtected
      rw [closingStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (close.bytes point closeProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have post : PrintReturnPost context parentReserve (putCharacter registers (BitVec.ofNat 8 41))
      (properListRequests context (readByteReg origin .al) headRequests) origin out world after :=
    ⟨close.returned.trans (print_list_tail_caller_word head tailPost closingStack resources.ss resources.upper),
      by rw [close.stack,closingStack],
      by rw [close.pair,print_tail_put_character tailPost (BitVec.ofNat 8 41),head.pair],
      close.context,close.code,close.segments.trans (tailPost.segments.trans head.segments),
      close.direction.trans (tailPost.direction.trans head.direction),
      close.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      close.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans
          ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,close.queue.trans head.queue,
      by simpa only [properListRequests,head.teletype,List.append_assoc] using close.teletype⟩
  have eventsSound : events=
      (properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,closeEventsSound]
    simp only [properListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using post,by simpa only [readAl] using eventsSound,
    print_return_heap resources.heap post resources.upper,bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedProperListObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedProperListObservedCurrentDraft.admitted_print_list_nil_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedConsListObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedListHeadObservedCurrentDraft FirmwareAdmittedListTailObservedCurrentDraft FirmwareAdmittedCloseObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original same admitted trace supplies
actual head/tail/closing or recursive tail. Uniform full Observed semantic IHs
receive derived resources and the SAME child, never a raw child or FirstReturn.
Original full parent posts/world/events/models and compatibility are retained. -/
/-- Every actual124 cons-tail first return derives its real head and four
saved-CDR tail instructions. The same remaining trace at124, actual AL32,
preserved DX and derived resources discharge the all-observed tail IH.
Original complete parent return/heap/byte/caller/raw-register posts and event
order are obtained from ONE run without a supplied successful tail endpoint. -/
theorem admitted_print_list_cons_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve tailReserve address tailAddress : Nat} {car : Ptr} {marker : Byte}
    {initialRegisters registers outRegisters : PrintRegisters}
    {headRequests tailRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.cell tailAddress)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (headMinimum : 8≤headReserve)
    (headBudget : headReserve+4≤parentReserve) (tailBudget : tailReserve≤parentReserve)
    (headIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names car (putCharacter initialRegisters marker)
      registers headRequests headReserve)
    (tailIH : AdmittedPrintListObservedGoal Compatible Protected context semantic names tailAddress (BitVec.ofNat 8 32)
      registers outRegisters tailRequests tailReserve)
    (initial : Compatible origin world)
    (observed : AdmittedBiosUntil Protected (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve outRegisters
      (consListRequests context marker headRequests tailRequests) origin out world after ∧
    events=(consListRequests context marker headRequests tailRequests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count origin out ∧ BiosExecution count origin out world after events ∧ observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(origin.regs .sp).toNat →
      ¬((origin.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨headCount,tailCount,middle,between,headEvents,tailEvents,
    headCost,eventPartition,headEventsSound,afterHead,headCpu,headBios,head,headHeap,tailBound,headCompatible⟩ :=
    admitted_print_head_observed_segment transport resources cell entry source readAl sameDx headMinimum headBudget headIH
      (Nat.le_refl _) excluded initial observed
  have originLower : 524≤(origin.regs .sp).toNat := by
    have lower := resources.lower
    omega
  have decremented : (origin.regs .sp-2).toNat=(origin.regs .sp).toNat-2 :=
    word_decrement_toNat (origin.regs .sp) 2 (by omega)
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [head.stack,decremented]
    have upper := resources.upper
    omega
  have middleBound : (middle.regs .sp).toNat+2≤(origin.regs .sp).toNat := by
    rw [head.stack,decremented]
    omega
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.cell tailAddress) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,closeCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios,tailCompatible⟩ :=
    admitted_print_list_bounded_until_typed transport head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored headCompatible afterHead
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum headBudget tailAuxiliary
  have tailResources := print_resources_weaken dispatch.2.2.1 tailBudget
  have tailPost := dispatch.2.2.2.1
  have tailStack := dispatch.2.2.2.2.2.1
  have tailEntry : (printListTailState tailAuxiliary middle (.cell tailAddress)).ip=124 := tailTarget
  have tailDx : (printListTailState tailAuxiliary middle (.cell tailAddress)).regs .dx=registers.dx :=
    (tailPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx head.pair)
  have tailObserved : AdmittedBiosUntil Protected
      (fun current => ((printListTailState tailAuxiliary middle (.cell tailAddress)).regs .sp).toNat<(current.regs .sp).toNat)
      closeCount (printListTailState tailAuxiliary middle (.cell tailAddress)) out between after tailEvents := by
    simpa only [tailStack] using afterTail
  obtain ⟨tailReturn,tailEventsSound,tailHeap,tailActualCpu,tailActualBios,tailObservation,compatible⟩ :=
    tailIH (printListTailState tailAuxiliary middle (.cell tailAddress)) between tailResources
      tailEntry tailSource tailBound tailPost.character tailDx tailCompatible closeCount out after tailEvents tailObserved
  have headSound := headBios
  rw [headEventsSound] at headSound
  have tailSound := tailActualBios
  rw [tailEventsSound] at tailSound
  have completed := print_list_cons_completion resources headSound head headHeap tailBound headMinimum
    headBudget tailBudget tailAuxiliary tailSound tailReturn
  have eventsSound : events=
      (consListRequests context (readByteReg origin .al) headRequests tailRequests).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,tailEventsSound]
    simp only [consListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using completed.2.2.1,by simpa only [readAl] using eventsSound,
    completed.2.2.2,bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedConsListObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsListObservedCurrentDraft.admitted_print_list_cons_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedNameFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedNameHeadFirstDraft
open FirmwareAdmittedEmptyNameFirstDraft FirmwareAdmittedNameObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Structural existence induction
constructs genuine prefixes and Until before full-post calibration. Restricted
actual151 availability remains an independent environment input; its inhabitation is unproved. -/
theorem admitted_print_name_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    (name : List Byte) {context : PrintContext} :
    ∀ {before : State} {world : BiosWorld} {offset : Nat},
      RuntimeCodeLoaded before → before.ip=174 →
      before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.segments .ss=0x7c0 →
      before.flags.direction=false → 520≤(before.regs .sp).toNat →
      (before.regs .sp).toNat+1<32768 → PrintContextRep context before →
      SymbolName before offset name → before.regs .si=BitVec.ofNat 16 offset →
      offset+name.length<(before.regs .sp).toNat-8 → Compatible before world →
      ∃ count out after,
        AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
        PrintNamePost context name before out world after ∧
        ArchitectureCore.Steps count before out ∧
        BiosExecution count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
        observeBiosEvents world ((nameRequests context name).map BiosEvent.teletype)=some after ∧
        Compatible out after := by
  induction name with
  | nil =>
    intro before world offset code entry cs ds ss direction lower upper rep represented source separate initial
    obtain ⟨actualUntil,post,cpu,bios,observed,compatible⟩ :=
      admitted_print_name_empty_first_return (Protected := Protected)
        transport code entry direction upper rep represented source initial false
    exact ⟨4,execute .ret 1 (printAtomByte false before),world,
      by simpa only [nameRequests,List.flatMap_nil,List.map_nil] using actualUntil,
      post,cpu,by simpa only [nameRequests,List.flatMap_nil,List.map_nil] using bios,
      by simpa only [nameRequests,List.flatMap_nil,List.map_nil] using observed,compatible⟩
  | cons byte rest ih =>
    intro before world offset code entry cs ds ss direction lower upper rep represented source separate initial
    obtain ⟨headCount,middle,middleWorld,headPrefix,headCpu,headBios,headPost,wholeName,
      tailName,tailSource,headQueue,headOutput,headCompatible⟩ :=
      admitted_print_name_head_first_prefix (Protected := Protected)
        transport availability code entry cs ds ss direction lower upper rep represented source separate initial
    have middleCS : middle.segments .cs=0x7c0 := (congrFun headPost.segments .cs).trans cs
    have middleDS : middle.segments .ds=0x7c0 := (congrFun headPost.segments .ds).trans ds
    have middleSS : middle.segments .ss=0x7c0 := (congrFun headPost.segments .ss).trans ss
    have middleDirection : middle.flags.direction=false := headPost.direction.trans direction
    have tailSeparate : offset+1+rest.length<(middle.regs .sp).toNat-8 := by
      rw [headPost.stack]
      simp only [List.length_cons] at separate
      omega
    obtain ⟨tailCount,out,after,tailUntil,tailPost,tailCpu,tailBios,tailObserved,tailCompatible⟩ :=
      ih (before := middle) (world := middleWorld) (offset := offset+1)
        headPost.code headPost.entry middleCS middleDS middleSS middleDirection
        (by rw [headPost.stack]; exact lower) (by rw [headPost.stack]; exact upper)
        headPost.context tailName tailSource tailSeparate headCompatible
    have parentTail : AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        tailCount middle out middleWorld after ((nameRequests context rest).map BiosEvent.teletype) := by
      simpa only [headPost.stack] using tailUntil
    have whole : AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (headCount+6+tailCount) before out world after
        ((nameRequests context (byte::rest)).map BiosEvent.teletype) := by
      simpa only [nameRequests,List.flatMap_cons,List.map_append] using headPrefix.append_until parentTail
    obtain ⟨post,eventsSound,cpu,bios,observed,compatible⟩ :=
      admitted_print_name_observed_first_return (Protected := Protected)
        transport (byte::rest) code entry cs ds ss direction lower upper rep represented source separate initial whole
    exact ⟨headCount+6+tailCount,out,after,whole,post,cpu,bios,observed,compatible⟩

end SectorLisp.X86.FirmwareAdmittedNameFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNameFirstDraft.admitted_print_name_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedAtomObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedNamePointerObservedDraft FirmwareAdmittedNameObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original atom170 observation keeps
its actual pointer TEST AF and same174 suffix. Current pointer50 and finite
name116 replace only firmware-dependent extraction; all original name, caller,
register, world and semantic atom fields are preserved. No raw-to-SAME inverse,
firmware availability or successful child endpoint is used. -/

private theorem atom_context_frame {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Every actual atom PrintObject170 first return takes the real TEST/JS
classification with its observed AF choice, then the same represented174 name
loop. Complete name/caller/raw-register frames and semantic events are derived
for that actual endpoint; a successful child/output or chosen AF is not supplied. -/
theorem admitted_print_atom_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {offset count : Nat} {name : List Byte} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintNamePost context name before out world after ∧
    events=(nameRequests context name).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
    observeBiosEvents world events=some after ∧ Compatible out after := by
  have bound : (before.regs .si).toNat<32768 := by
    rw [source]
    simp only [BitVec.toNat_ofNat]
    have nameBound := represented.bound
    omega
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨pointerAuxiliary,remaining,cost,tail,loopCode,frame,loopCompatible⟩ :=
    admitted_name_pointer_two_observed_suffix (Protected := Protected)
      (ceiling := (before.regs .sp).toNat) transport code entry (Nat.le_refl _) initial observed
  have atLoop := print_pointer_dispatch_ip pointerAuxiliary entry bound
  have loopCS : (printPointerDispatch pointerAuxiliary before).segments .cs=0x7c0 :=
    (congrFun frame.segments .cs).trans cs
  have loopDS : (printPointerDispatch pointerAuxiliary before).segments .ds=0x7c0 :=
    (congrFun frame.segments .ds).trans ds
  have loopSS : (printPointerDispatch pointerAuxiliary before).segments .ss=0x7c0 :=
    (congrFun frame.segments .ss).trans ss
  have loopDirection : (printPointerDispatch pointerAuxiliary before).flags.direction=false :=
    frame.direction.trans direction
  have loopSource : (printPointerDispatch pointerAuxiliary before).regs .si=BitVec.ofNat 16 offset :=
    (congrFun frame.registers .si).trans source
  have loopContext := atom_context_frame rep (congrFun frame.registers .bx)
  have loopName := print_control_name represented frame
  have loopRun : AdmittedBiosUntil Protected
      (fun current => ((printPointerDispatch pointerAuxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printPointerDispatch pointerAuxiliary before) out world after events := by
    simpa only [frame.registers] using tail
  obtain ⟨post,eventSound,cpu,bios,observation,compatible⟩ :=
    admitted_print_name_observed_first_return (Protected := Protected) transport name
      (before := printPointerDispatch pointerAuxiliary before) (out := out)
      (world := world) (after := after) (offset := offset) (count := remaining) (events := events)
      loopCode atLoop loopCS loopDS loopSS loopDirection
      (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact upper)
      loopContext loopName loopSource (by rw [frame.registers]; exact separate) loopCompatible loopRun
  have raw := bios_until_raw (admitted_until_erases observed)
  exact ⟨print_control_name_post frame post,eventSound,bios_until_steps (admitted_until_erases observed),
    raw,bios_execution_observed raw,compatible⟩

/-- The actual170 atom first-return result realizes PRINT for the same named
atom, including raw AX/DX semantics, using the original represented name and
symbol lookup. No semantic result is assumed of the actual endpoint. -/
theorem admitted_print_atom_observed_semantic_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {offset count : Nat} {name : List Byte} {events : List BiosEvent}
    (semantic : AssemblyLisp.EvalState) (names : SymbolNames) (lookup : names offset=some name)
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintNamePost context name before out world after ∧
    events=(nameRequests context name).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
    PrintObject context semantic names (.atom offset) (printRegistersOf before)
      (printRegistersOf out) (nameRequests context name) ∧
    observeBiosEvents world events=some after ∧ Compatible out after := by
  obtain ⟨post,eventSound,cpu,bios,observation,compatible⟩ :=
    admitted_print_atom_observed_first_return (Protected := Protected) transport code entry cs ds ss direction lower upper
      rep represented source separate initial observed
  have meaning : PrintObject context semantic names (.atom offset) (printRegistersOf before)
      (printRegistersOf out) (nameRequests context name) := by
    rw [post.pair]
    exact .atom lookup represented.nonzero
  exact ⟨post,eventSound,cpu,bios,meaning,observation,compatible⟩

end SectorLisp.X86.FirmwareAdmittedAtomObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAtomObservedDraft.admitted_print_atom_observed_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedAtomObservedDraft.admitted_print_atom_observed_semantic_first_return


namespace SectorLisp.X86.FirmwareAdmittedProperListCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft

/-- The proper-list NIL case constructs head, actual five-step tail and
closing firmware return. Only the uniform semantic head IH is a premise. -/
theorem admitted_print_proper_list_available_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address parentReserve headReserve : Nat} {car : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    (cell : semantic.data.heap address=some (car,.atom 0))
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (headIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve) (tailAuxiliary closeAuxiliary : Bool) :
    AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers
      (putCharacter headRegisters (BitVec.ofNat 8 41)) (properListRequests context marker headRequests) parentReserve := by
  intro origin world resources entry source bounded readAl sameDx initial
  have initialHeadRegisters : putCharacter (printRegistersOf origin) (readByteReg origin .al)=
      putCharacter registers marker := by
    rw [readAl]
    apply put_character_same_dx marker
    exact sameDx
  have actualHeadIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car
      (putCharacter (printRegistersOf origin) (readByteReg origin .al)) headRegisters headRequests headReserve := by
    simpa only [initialHeadRegisters] using headIH
  obtain ⟨headCount,middle,between,actualHead,headCpu,headRun,head,headHeap,headCompatible⟩ :=
    FirmwareAdmittedListHeadFirstDraft.admitted_print_list_head_available_prefix
      transport availability resources cell entry source headMinimum budget initial actualHeadIH
  have nilBound : PtrInHeap semantic.data.next (.atom 0) := by
    change (0 : Nat)<32768
    decide
  have dispatch := print_tail_resources_execution resources head headHeap nilBound headMinimum budget tailAuxiliary
  obtain ⟨tailPrefix,tailCpu,tailBios,tailResources,fullTailPost,tailTarget,tailStack,tailSource,tailCompatible⟩ :=
    FirmwareAdmittedListTailCurrentDraft.compatible_print_tail_resources_execution
      transport resources head headHeap nilBound headMinimum budget tailAuxiliary headCompatible
  have closingResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have closingStack := dispatch.2.2.2.2.2.1
  have closingEntry : (printListTailState tailAuxiliary middle (.atom 0)).ip=145 := by
    simpa only [printListTailTarget,ite_true] using dispatch.2.2.2.2.1
  have closingLower : 518≤((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat := by
    have original := closingResources.lower
    omega
  obtain ⟨closeCount,out,after,closeActual,close,closeCpu,closeBios,closeObserved,closeCompatible⟩ :=
    FirmwareAdmittedCloseFirstDraft.admitted_print_close_available_first_return
      transport availability closingResources.code closingEntry closingResources.cs closingResources.ss
      closingLower closingResources.upper closingResources.context closeAuxiliary tailCompatible
  have prefixRun : BiosExecution (headCount+5) origin (printListTailState tailAuxiliary middle (.atom 0))
      world between ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,List.append_nil] using bios_execution_append headRun dispatch.2.1
  have run : BiosExecution ((headCount+5)+closeCount) origin out world after
      ((properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype) := by
    simpa only [properListRequests,List.map_append,List.append_assoc] using bios_execution_append prefixRun closeBios
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have closeProtected : PutCharBootProtected (printListTailState tailAuxiliary middle (.atom 0)) point := by
      unfold PutCharBootProtected
      rw [closingStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (close.bytes point closeProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have post : PrintReturnPost context parentReserve (putCharacter headRegisters (BitVec.ofNat 8 41))
      (properListRequests context (readByteReg origin .al) headRequests) origin out world after :=
    ⟨close.returned.trans (print_list_tail_caller_word head tailPost closingStack resources.ss resources.upper),
      by rw [close.stack,closingStack],
      by rw [close.pair,print_tail_put_character tailPost (BitVec.ofNat 8 41),head.pair],
      close.context,close.code,close.segments.trans (tailPost.segments.trans head.segments),
      close.direction.trans (tailPost.direction.trans head.direction),
      close.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      close.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans
          ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,close.queue.trans head.queue,
      by simpa only [properListRequests,head.teletype,List.append_assoc] using close.teletype⟩
  have closingParent : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      closeCount (printListTailState tailAuxiliary middle (.atom 0)) out between after
      ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) := by
    simpa only [closingStack] using closeActual
  have actual : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      ((headCount+5)+closeCount) origin out world after
      ((properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,properListRequests,List.map_append,List.append_nil,List.append_assoc] using
      (actualHead.append_prefix tailPrefix).append_until closingParent
  have whole : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      ((headCount+5)+closeCount) origin out world after
      ((properListRequests context marker headRequests).map BiosEvent.teletype) := by
    simpa only [readAl] using actual
  have finalPost : PrintReturnPost context parentReserve (putCharacter headRegisters (BitVec.ofNat 8 41))
      (properListRequests context marker headRequests) origin out world after := by
    simpa only [readAl] using post
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨(headCount+5)+closeCount,out,after,whole,finalPost,
    print_return_heap resources.heap finalPost resources.upper,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,closeCompatible⟩

end SectorLisp.X86.FirmwareAdmittedProperListCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedProperListCurrentDraft.admitted_print_proper_list_available_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedConsListCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Only uniform semantic head/tail
FirstReturn IHs are supplied. Actualhead,cons4 and tailUntil are constructed
at original derivedresources; no successful machine child is a premise. -/
theorem admitted_print_cons_list_available_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address tailAddress parentReserve headReserve tailReserve : Nat} {car : Ptr} {marker : Byte}
    {registers headRegisters outRegisters : PrintRegisters}
    {headRequests tailRequests : List TeletypeRequest}
    (cell : semantic.data.heap address=some (car,.cell tailAddress))
    (headMinimum : 8≤headReserve) (headBudget : headReserve+4≤parentReserve)
    (tailBudget : tailReserve≤parentReserve)
    (headIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car
      (putCharacter registers marker) headRegisters headRequests headReserve)
    (tailIH : AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names tailAddress
      (BitVec.ofNat 8 32) headRegisters outRegisters tailRequests tailReserve) (auxiliary : Bool) :
    AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers
      outRegisters (consListRequests context marker headRequests tailRequests) parentReserve := by
  intro origin world resources entry source bounded readAl sameDx initial
  have initialHeadRegisters : putCharacter (printRegistersOf origin) (readByteReg origin .al)=
      putCharacter registers marker := by
    rw [readAl]
    apply put_character_same_dx marker
    exact sameDx
  have actualHeadIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car
      (putCharacter (printRegistersOf origin) (readByteReg origin .al)) headRegisters headRequests headReserve := by
    simpa only [initialHeadRegisters] using headIH
  obtain ⟨headCount,middle,between,actualHead,headCpu,headRun,head,headHeap,headCompatible⟩ :=
    FirmwareAdmittedListHeadFirstDraft.admitted_print_list_head_available_prefix
      transport availability resources cell entry source headMinimum headBudget initial actualHeadIH
  have tailBound : PtrInHeap semantic.data.next (.cell tailAddress) :=
    (resources.heap.children address car (.cell tailAddress) cell).2
  obtain ⟨tailPrefix,tailCpu,tailBios,tailResources,tailPost,tailTarget,tailStack,tailSource,tailCompatible⟩ :=
    FirmwareAdmittedListTailCurrentDraft.compatible_print_tail_resources_execution
      transport resources head headHeap tailBound headMinimum headBudget auxiliary headCompatible
  have tailDx : (printListTailState auxiliary middle (.cell tailAddress)).regs .dx=headRegisters.dx :=
    (tailPost.registers .dx (by decide) (by decide) (by decide)).trans (congrArg PrintRegisters.dx head.pair)
  obtain ⟨tailCount,out,after,tailUntil,tailReturn,tailHeap,childCpu,childBios,childObserved,compatible⟩ :=
    tailIH (printListTailState auxiliary middle (.cell tailAddress)) between
      (print_resources_weaken tailResources tailBudget) tailTarget tailSource tailBound
      tailPost.character tailDx tailCompatible
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      tailCount (printListTailState auxiliary middle (.cell tailAddress)) out between after
      (tailRequests.map BiosEvent.teletype) := by
    simpa only [tailStack] using tailUntil
  have whole : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      ((headCount+4)+tailCount) origin out world after
      ((consListRequests context marker headRequests tailRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,consListRequests,List.append_nil,List.map_append,List.append_assoc,readAl] using
      (actualHead.append_prefix tailPrefix).append_until parentTail
  obtain ⟨cpu,bios,post,heap⟩ := print_list_cons_completion resources headRun head headHeap
    tailBound headMinimum headBudget tailBudget auxiliary childBios tailReturn
  have finalPost : PrintReturnPost context parentReserve outRegisters
      (consListRequests context marker headRequests tailRequests) origin out world after := by
    simpa only [readAl] using post
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨(headCount+4)+tailCount,out,after,whole,finalPost,heap,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedConsListCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsListCurrentDraft.admitted_print_cons_list_available_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedPrintArgumentsGoalsDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintArgumentsNonemptyFirstDraft
open FirmwareAdmittedPrintArgumentsCrFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both actual PRINT159 branches use
an original finite PrintArgumentsBudget. The full uniform object semantic
refinement is an explicit dependency, to be discharged by the actual
object/list mutual proof. No selected machine child is supplied. -/
theorem admitted_print_arguments_first_return_of_object_refinement
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    (objectRefinement : ∀ pointer registers outRegisters requests reserve,
      PrintObjectBudget context semantic names pointer registers outRegisters requests reserve →
      AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names
        pointer registers outRegisters requests reserve)
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    AdmittedPrintArgumentsFirstReturnGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve := by
  intro before world resources entry marker source argumentsBound firstBound pair initial
  cases meaning with
  | empty object =>
    have zero : before.regs .si=0 := marker
    exact admitted_print_arguments_cr_first_return transport availability
      (objectRefinement _ _ _ _ _ object) (print_object_budget_lower object)
      resources entry zero source firstBound pair false initial
  | nonempty nonzero object =>
    have rawNonzero : before.regs .si≠0 := by
      intro zero
      have same : encodePtr arguments=encodePtr (.atom 0) := marker.symm.trans zero
      exact nonzero (encodePtr_injective resources.heap.capacity argumentsBound
        (by change 0<32768; decide) same)
    exact admitted_print_arguments_nonempty_first_return transport
      (objectRefinement _ _ _ _ _ object) resources entry rawNonzero source firstBound pair false initial

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsFirstDraft.admitted_print_arguments_first_return_of_object_refinement


namespace SectorLisp.X86.FirmwareAdmittedPrintAtomObservedGoalDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedAtomObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original atom resource base8 obtains
its represented name from the original symbols field. Current actual atom170
observation derives the full original return post and heap; no recursive child
or firmware availability premise is added to this Observed theorem. -/
theorem admitted_print_atom_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {offset : Nat} {name : List Byte} {registers : PrintRegisters}
    (lookup : names offset=some name) :
    AdmittedPrintObjectObservedGoal Compatible Protected context semantic names (.atom offset) registers
      (nameRegisters name registers) (nameRequests context name) 8 := by
  intro before world resources entry source bounded registersSame initial count out after events observed
  have named := resources.symbols offset name lookup
  have lower : 520≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨namePost,eventSound,cpu,bios,observation,compatible⟩ :=
    admitted_print_atom_observed_first_return (Protected := Protected) transport
      resources.code entry resources.cs resources.heap.ds resources.ss resources.direction
      lower resources.upper resources.context named.1 source named.2 initial observed
  have post : PrintReturnPost context 8 (nameRegisters name registers) (nameRequests context name)
      before out world after := by
    simpa only [registersSame] using print_name_return_post namePost
  exact ⟨post,eventSound,print_return_heap resources.heap post resources.upper,cpu,bios,observation,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintAtomObservedGoalDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintAtomObservedGoalDraft.admitted_print_atom_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedAtomFirstDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedNameBytePrefixDraft FirmwareAdmittedNameFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original170 resources construct
actualTEST/JS prefix2 then finiteName genuineUntil. The independent151 firmware
availability is an explicit environment input; no inhabitant is claimed.
No Raw or Observed return is converted into a constructive SAME trace. -/
theorem admitted_print_atom_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintNamePost context name before out world after ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      observeBiosEvents world ((nameRequests context name).map BiosEvent.teletype)=some after ∧ Compatible out after := by
  have bound : (before.regs .si).toNat<32768 := by
    rw [source]
    simp only [BitVec.toNat_ofNat]
    have nameBound := represented.bound
    omega
  obtain ⟨first,testCode,testSp⟩ := admitted_name_cpu_one_prefix (Protected := Protected)
    (ceiling := (before.regs .sp).toNat) world code .pointerTest entry (by decide) (by decide) false (Nat.le_refl _)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 before (printPointerTest false before) world world [] at first
  change RuntimeCodeLoaded (printPointerTest false before) at testCode
  change (printPointerTest false before).regs .sp=before.regs .sp at testSp
  have testIp : (printPointerTest false before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  obtain ⟨second,loopCode,loopSp⟩ := admitted_name_cpu_one_prefix (Protected := Protected)
    (ceiling := (before.regs .sp).toNat) world testCode .listBranch testIp (by decide) (by decide) false
    (by rw [testSp]; exact Nat.le_refl _)
  change AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    1 (printPointerTest false before) (printPointerDispatch false before) world world [] at second
  have pointerPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (printPointerDispatch false before) world world [] := by
    simpa only [List.nil_append] using first.append_prefix second
  have original := print_pointer_dispatch_execution code entry false world
  have frame := original.2.2
  have loopEntry := print_pointer_dispatch_ip false entry bound
  have loopContext : PrintContextRep context (printPointerDispatch false before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,frame.registers] using rep.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,frame.registers] using rep.color
  have loopName := print_control_name represented frame
  obtain ⟨nameCount,out,after,nameUntil,namePost,nameCpu,nameBios,nameObserved,compatible⟩ :=
    admitted_print_name_available_first_return (Protected := Protected) transport availability name
      original.2.1 loopEntry ((congrFun frame.segments .cs).trans cs)
      ((congrFun frame.segments .ds).trans ds) ((congrFun frame.segments .ss).trans ss)
      (frame.direction.trans direction) (by rw [frame.registers]; exact lower)
      (by rw [frame.registers]; exact upper) loopContext loopName
      ((congrFun frame.registers .si).trans source) (by rw [frame.registers]; exact separate)
      (pointerPrefix.compatible transport initial)
  have parentTail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      nameCount (printPointerDispatch false before) out world after
      ((nameRequests context name).map BiosEvent.teletype) := by
    simpa only [frame.registers] using nameUntil
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (2+nameCount) before out world after ((nameRequests context name).map BiosEvent.teletype) := by
    simpa only [List.nil_append] using pointerPrefix.append_until parentTail
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨2+nameCount,out,after,whole,print_control_name_post frame namePost,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedAtomFirstDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAtomFirstDraft.admitted_print_atom_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedDottedAtomObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedDottedCharacterObservedCurrentDraft FirmwareAdmittedAtomObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actualparentstop gives the atom
child cut after the same dotted character segment. CurrentfiniteName Observed
consumes that SAME170 trace; saved145, full post and remaining145 trace follow. -/
/-- From ONE actual140 outer first-return trace, extract its real dotted
separator and the actual170 atom first return using the saved145 word.
The name and child resources are derived from the original byte/stack frame;
all original dotted-atom post fields, actual events/count/world and the same
remaining145 trace follow without a selected atom endpoint or count premise. -/
theorem admitted_print_dotted_atom_observed_segment
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {events : List BiosEvent} {heap : Heap} {next offset : Nat} {name : List Byte}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt totalCount before finalOut world finalAfter events) :
    ∃ (firstCount remaining : Nat) (atomOut : State) (atomWorld : BiosWorld)
      (atomPrefixEvents tailEvents : List BiosEvent),
      totalCount=firstCount+remaining ∧ events=atomPrefixEvents++tailEvents ∧
      atomPrefixEvents=(characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype ∧
      AdmittedBiosUntil Protected halt remaining atomOut finalOut atomWorld finalAfter tailEvents ∧
      ArchitectureCore.Steps firstCount before atomOut ∧
      BiosExecution firstCount before atomOut world atomWorld atomPrefixEvents ∧
      PrintDottedAtomPost context name before atomOut world atomWorld ∧ MachineHeap atomOut heap next ∧ Compatible atomOut atomWorld := by
  obtain ⟨characterCount,afterCharacterCount,middle,between,characterEvents,afterCharacterEvents,
    characterCost,characterPartition,characterEventsSound,afterCharacter,characterCpu,characterBios,
    character,middleHeap,middleCompatible⟩ :=
    admitted_print_dotted_character_observed_segment transport heapRep code entry cs ss lower upper rep
      bounded excluded initial observed
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have middleLower : 520≤(middle.regs .sp).toNat := by
    rw [character.stack,decrement]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [character.stack,decrement]
    omega
  have middleSeparate : offset+name.length<(middle.regs .sp).toNat-8 := by
    rw [character.stack,decrement]
    omega
  have middleName := print_dotted_character_name represented heapRep.ds character separate
  have middleSource : middle.regs .si=BitVec.ofNat 16 offset := character.source.trans source
  have middleBound : (middle.regs .sp).toNat≤ceiling := by
    rw [character.stack,decrement]
    omega
  have atomEndpoint : (middle.regs .sp).toNat<(finalOut.regs .sp).toNat := by
    have stopped := admitted_until_stopped afterCharacter
    have beyond : ceiling<(finalOut.regs .sp).toNat := by
      by_cases within : (finalOut.regs .sp).toNat≤ceiling
      · exact False.elim (excluded finalOut within stopped)
      · omega
    omega
  obtain ⟨atomCount,remaining,atomOut,atomWorld,atomEvents,tailEvents,
    atomCost,atomPartition,atomRun,atomGuarded,remainder⟩ := admitted_until_first_cut
      (childHalt := fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      afterCharacter atomEndpoint
  obtain ⟨atom,atomEventsSound,atomCpu,atomBios,atomObserved,compatible⟩ :=
    admitted_print_atom_observed_first_return transport character.code character.entry
      ((congrFun character.segments .cs).trans cs) middleHeap.ds
      ((congrFun character.segments .ss).trans ss) (character.direction.trans direction)
      middleLower middleUpper character.context middleName middleSource middleSeparate middleCompatible atomRun
  have run : BiosExecution (characterCount+atomCount) before atomOut world atomWorld
      (characterEvents++atomEvents) := bios_execution_append characterBios atomBios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → atomOut.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (atom.registers reg notAx notDx notSi notSp).trans
      (character.registers reg notAx notDx notSp)
  have result : PrintDottedAtomPost context name before atomOut world atomWorld :=
    ⟨atom.returned.trans character.savedReturn,
      by rw [atom.stack,character.stack]; exact stackCancel,
      by rw [atom.source,character.source],by rw [atom.pair,character.pair],
      atom.context,atom.code,atom.segments.trans character.segments,
      atom.direction.trans character.direction,atom.interrupt.trans character.interrupt,
      atom.trap.trans character.trap,frame,
      fun point protection => print_dotted_atom_bytes lower character atom protection,
      atom.queue.trans character.queue,
      by rw [atom.teletype,character.teletype,List.append_assoc]⟩
  have eventsSound : characterEvents++atomEvents=
      (characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype := by
    rw [characterEventsSound,atomEventsSound,List.map_append]
  refine ⟨characterCount+atomCount,remaining,atomOut,atomWorld,characterEvents++atomEvents,tailEvents,
    by omega,?_,eventsSound,remainder,bios_execution_steps run,run,result,
    print_name_heap middleHeap atom middleUpper,compatible⟩
  rw [characterPartition,atomPartition,List.append_assoc]


end SectorLisp.X86.FirmwareAdmittedDottedAtomObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedAtomObservedCurrentDraft.admitted_print_dotted_atom_observed_segment


namespace SectorLisp.X86.FirmwareAdmittedPrintAtomFirstGoalDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft FirmwareAdmittedAtomFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original atom resources8 derive the
same named byte-list and final heap/return post. Genuine170 first return comes
from actualpointer2 and finiteNameUntil, independently of any Observed proof. -/
theorem admitted_print_atom_available_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {offset : Nat} {name : List Byte} {registers : PrintRegisters}
    (lookup : names offset=some name) :
    AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names (.atom offset) registers
      (nameRegisters name registers) (nameRequests context name) 8 := by
  intro before world resources entry source bounded registersSame initial
  have named := resources.symbols offset name lookup
  have lower : 520≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨count,out,after,whole,namePost,cpu,bios,observation,compatible⟩ :=
    admitted_print_atom_available_first_return (Protected := Protected) transport availability
      resources.code entry resources.cs resources.heap.ds resources.ss resources.direction
      lower resources.upper resources.context named.1 source named.2 initial
  have post : PrintReturnPost context 8 (nameRegisters name registers) (nameRequests context name)
      before out world after := by
    simpa only [registersSame] using print_name_return_post namePost
  exact ⟨count,out,after,whole,post,print_return_heap resources.heap post resources.upper,
    cpu,bios,observation,compatible⟩

end SectorLisp.X86.FirmwareAdmittedPrintAtomFirstGoalDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintAtomFirstGoalDraft.admitted_print_atom_available_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedDottedAtomCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedDottedCharacterCurrentDraft FirmwareAdmittedAtomFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Genuine dottedcharacter actualPrefix and
finiteatom FirstReturn produce145 withoriginalSP. Result is a parentPREFIX;
closing145 remains separate. Availabilityexternal, noObserved→Firstinverse. -/
theorem admitted_print_dotted_atom_available_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) ∧
      PrintDottedAtomPost context name before out world after ∧ MachineHeap out heap next ∧ Compatible out after := by
  obtain ⟨firstCount,middle,between,firstPrefix,firstCpu,firstBios,character,middleHeap,middleCompatible⟩ :=
    admitted_print_dotted_character_available_prefix (Protected := Protected) transport availability
      heapRep code entry cs ss lower upper rep initial
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have middleLower : 520≤(middle.regs .sp).toNat := by
    rw [character.stack,decrement]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [character.stack,decrement]
    omega
  have middleSeparate : offset+name.length<(middle.regs .sp).toNat-8 := by
    rw [character.stack,decrement]
    omega
  have middleName := print_dotted_character_name represented heapRep.ds character separate
  have middleSource : middle.regs .si=BitVec.ofNat 16 offset := character.source.trans source
  obtain ⟨secondCount,out,after,atomUntil,atom,secondCpu,secondBios,atomObserved,compatible⟩ :=
    admitted_print_atom_available_first_return (Protected := Protected) transport availability
      character.code character.entry ((congrFun character.segments .cs).trans cs) middleHeap.ds
      ((congrFun character.segments .ss).trans ss) (character.direction.trans direction)
      middleLower middleUpper character.context middleName middleSource middleSeparate middleCompatible
  have run : BiosExecution (firstCount+secondCount) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) := by
    simpa only [List.map_append] using bios_execution_append firstBios secondBios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (atom.registers reg notAx notDx notSi notSp).trans
      (character.registers reg notAx notDx notSp)
  have result : PrintDottedAtomPost context name before out world after :=
    ⟨atom.returned.trans character.savedReturn,
      by rw [atom.stack,character.stack]; exact stackCancel,
      by rw [atom.source,character.source],by rw [atom.pair,character.pair],
      atom.context,atom.code,atom.segments.trans character.segments,
      atom.direction.trans character.direction,atom.interrupt.trans character.interrupt,
      atom.trap.trans character.trap,frame,
      fun point protection => print_dotted_atom_bytes lower character atom protection,
      atom.queue.trans character.queue,
      by rw [atom.teletype,character.teletype,List.append_assoc]⟩
  have parentAtom := admitted_child_until_parent_prefix
    (parentHalt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    (fun current hit => by rw [character.stack,decrement]; omega) atomUntil
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (firstCount+secondCount) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) := by
    simpa only [List.map_append] using firstPrefix.append_prefix parentAtom
  exact ⟨firstCount+secondCount,out,after,whole,bios_execution_steps run,run,result,
    print_name_heap middleHeap atom middleUpper,compatible⟩

end SectorLisp.X86.FirmwareAdmittedDottedAtomCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedAtomCurrentDraft.admitted_print_dotted_atom_available_prefix


namespace SectorLisp.X86.FirmwareAdmittedDottedTailObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedDottedAtomObservedCurrentDraft FirmwareAdmittedCloseObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Sameparent140 trace is decomposed
into actualdotted atom145 return and closing149 trace. FulloriginalDottedTail
post/heap/world/events/models and compatibility remain; no successfultrace IH. -/
/-- Every actual140 first-SP-return traverses its actual dotted separator,
atom name/RET145 and remaining closing trace. Full original dotted-tail
caller/SP/SI/raw-register/heap/byte posts and semantic events are derived for
the actual endpoint/world, without selected firmware/output/count premises. -/
theorem admitted_print_dotted_tail_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent} {heap : Heap} {next offset : Nat} {name : List Byte}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintDottedTailPost context name before out world after ∧
    events=(dottedTailRequests context name).map BiosEvent.teletype ∧
    MachineHeap out heap next ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out world after events ∧ observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨firstCount,closeCount,middle,between,atomEvents,closeEvents,
    atomCost,eventPartition,atomEventsSound,afterAtom,atomCpu,atomBios,atom,middleHeap,middleCompatible⟩ :=
    admitted_print_dotted_atom_observed_segment transport heapRep code entry cs ss direction lower upper
      rep represented source separate (Nat.le_refl _) excluded initial observed
  have middleLower : 518≤(middle.regs .sp).toNat := by
    rw [atom.stack]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [atom.stack]
    exact upper
  have closingObserved : AdmittedBiosUntil Protected
      (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      closeCount middle out between after closeEvents := by
    simpa only [atom.stack] using afterAtom
  obtain ⟨close,closeEventsSound,closeCpu,closeBios,closeObserved,compatible⟩ :=
    admitted_print_list_close_observed_first_return transport atom.code atom.entry
      ((congrFun atom.segments .cs).trans cs) ((congrFun atom.segments .ss).trans ss)
      middleLower middleUpper atom.context middleCompatible closingObserved
  have result : PrintDottedTailPost context name before out world after :=
    ⟨close.returned.trans (print_dotted_atom_caller_word atom ss upper),
      by rw [close.stack,atom.stack],
      (close.registers .si (by decide) (by decide) (by decide)).trans atom.source,
      by simpa only [dottedTailRegisters,atom.pair] using close.pair,close.context,close.code,close.segments.trans atom.segments,
      close.direction.trans atom.direction,close.interrupt.trans atom.interrupt,
      close.trap.trans atom.trap,
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans (atom.registers reg notAx notDx notSi notSp),
      fun point protection => print_dotted_tail_bytes atom close protection,
      close.queue.trans atom.queue,
      by simpa only [dottedTailRequests,atom.teletype,List.append_assoc] using close.teletype⟩
  have eventsSound : events=(dottedTailRequests context name).map BiosEvent.teletype := by
    rw [eventPartition,atomEventsSound,closeEventsSound]
    simp only [dottedTailRequests,List.map_append]
  exact ⟨result,eventsSound,print_close_heap middleHeap close middleUpper,
    bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedDottedTailObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedTailObservedCurrentDraft.admitted_print_dotted_tail_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedDottedTailCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedDottedAtomCurrentDraft FirmwareAdmittedCloseFirstDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Dottedprefix reaches145 withsameSP,
then genuinecloseUntil returnsoriginalcaller. Fullpost/resources unchanged;
independentavailabilityexternal, no successfulendpointpremise. -/
theorem admitted_print_dotted_tail_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (closeAuxiliary : Bool) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after ((dottedTailRequests context name).map BiosEvent.teletype) ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((dottedTailRequests context name).map BiosEvent.teletype) ∧
      PrintDottedTailPost context name before out world after ∧ MachineHeap out heap next ∧
      observeBiosEvents world ((dottedTailRequests context name).map BiosEvent.teletype)=some after ∧
      Compatible out after := by
  obtain ⟨firstCount,middle,between,firstPrefix,firstCpu,firstBios,atom,middleHeap,middleCompatible⟩ :=
    admitted_print_dotted_atom_available_prefix (Protected := Protected) transport availability
      heapRep code entry cs ss direction lower upper rep represented source separate initial
  have middleLower : 518≤(middle.regs .sp).toNat := by
    rw [atom.stack]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [atom.stack]
    exact upper
  obtain ⟨secondCount,out,after,closeUntil,close,secondCpu,secondBios,closeObserved,compatible⟩ :=
    admitted_print_close_available_first_return (Protected := Protected) transport availability
      atom.code atom.entry ((congrFun atom.segments .cs).trans cs) ((congrFun atom.segments .ss).trans ss)
      middleLower middleUpper atom.context closeAuxiliary middleCompatible
  have run : BiosExecution (firstCount+secondCount) before out world after
      ((dottedTailRequests context name).map BiosEvent.teletype) := by
    simpa only [dottedTailRequests,List.map_append] using bios_execution_append firstBios secondBios
  have result : PrintDottedTailPost context name before out world after :=
    ⟨close.returned.trans (print_dotted_atom_caller_word atom ss upper),
      by rw [close.stack,atom.stack],
      (close.registers .si (by decide) (by decide) (by decide)).trans atom.source,
      by simpa only [dottedTailRegisters,atom.pair] using close.pair,close.context,close.code,close.segments.trans atom.segments,
      close.direction.trans atom.direction,close.interrupt.trans atom.interrupt,
      close.trap.trans atom.trap,
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans (atom.registers reg notAx notDx notSi notSp),
      fun point protection => print_dotted_tail_bytes atom close protection,
      close.queue.trans atom.queue,
      by simpa only [dottedTailRequests,atom.teletype,List.append_assoc] using close.teletype⟩
  have parentClose : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      secondCount middle out between after ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) := by
    simpa only [atom.stack] using closeUntil
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (firstCount+secondCount) before out world after ((dottedTailRequests context name).map BiosEvent.teletype) := by
    simpa only [dottedTailRequests,List.map_append] using firstPrefix.append_until parentClose
  exact ⟨firstCount+secondCount,out,after,whole,bios_execution_steps run,run,result,
    print_close_heap middleHeap close middleUpper,bios_execution_observed run,compatible⟩

end SectorLisp.X86.FirmwareAdmittedDottedTailCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedTailCurrentDraft.admitted_print_dotted_tail_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedDottedListObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedListHeadObservedCurrentDraft FirmwareAdmittedListTailObservedCurrentDraft FirmwareAdmittedDottedTailObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actualhead/CARchild/tail5/dotted
atom/closing come from this SAME124 trace. OriginaluniformheadObserved IH,
logicalname lookup and alloriginalresources are retained. -/
/-- Every actual124 non-NIL atom-tail first return derives its real head,
saved-CDR dispatch145/140 and complete actual dotted-tail return. Original
name/resources and the actual head frame derive the successor's readable
name, source and stack. Full original list return/heap/byte/caller/raw-register
posts and semantic events follow from ONE observed run; only the universal
head IH of the eventual mutual induction remains as a recursive premise. -/
theorem admitted_print_list_dotted_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address offset : Nat} {car : Ptr} {marker : Byte} {name : List Byte}
    {initialRegisters headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.atom offset)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (lookup : names offset=some name) (nonNil : offset ≠ 0)
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (headIH : AdmittedPrintObjectObservedGoal Compatible Protected context semantic names car (putCharacter initialRegisters marker)
      headRegisters headRequests headReserve)
    (initial : Compatible origin world)
    (observed : AdmittedBiosUntil Protected (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context marker headRequests name) origin out world after ∧
    events=(dottedListRequests context marker headRequests name).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count origin out ∧ BiosExecution count origin out world after events ∧ observeBiosEvents world events=some after ∧ Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(origin.regs .sp).toNat →
      ¬((origin.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨headCount,tailCount,middle,between,headEvents,tailEvents,
    headCost,eventPartition,headEventsSound,afterHead,headCpu,headBios,head,headHeap,tailBound,headCompatible⟩ :=
    admitted_print_head_observed_segment transport resources cell entry source readAl sameDx headMinimum budget headIH
      (Nat.le_refl _) excluded initial observed
  have originLower : 524≤(origin.regs .sp).toNat := by
    have lower := resources.lower
    omega
  have decremented : (origin.regs .sp-2).toNat=(origin.regs .sp).toNat-2 :=
    word_decrement_toNat (origin.regs .sp) 2 (by omega)
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [head.stack,decremented]
    have upper := resources.upper
    omega
  have middleBound : (middle.regs .sp).toNat+2≤(origin.regs .sp).toNat := by
    rw [head.stack,decremented]
    omega
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.atom offset) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,dottedCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios,tailCompatible⟩ :=
    admitted_print_list_bounded_until_typed transport head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored headCompatible afterHead
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum budget tailAuxiliary
  have dottedResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have dottedStack := dispatch.2.2.2.2.2.1
  have dottedEntry : (printListTailState tailAuxiliary middle (.atom offset)).ip=140 := by
    simpa only [printListTailTarget,if_neg nonNil] using tailTarget
  have dottedName := dottedResources.symbols offset name lookup
  have dottedLower : 522≤((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat := by
    have lower := dottedResources.lower
    omega
  have separate : offset+name.length<((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat-10 := by
    have extent := dottedName.2
    omega
  have dottedObserved : AdmittedBiosUntil Protected
      (fun current => ((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat<(current.regs .sp).toNat)
      dottedCount (printListTailState tailAuxiliary middle (.atom offset)) out between after tailEvents := by
    simpa only [dottedStack] using afterTail
  obtain ⟨dotted,dottedEventsSound,outHeap,dottedCpu,dottedBios,dottedObserved,compatible⟩ :=
    admitted_print_dotted_tail_observed_first_return transport dottedResources.heap dottedResources.code dottedEntry
      dottedResources.cs dottedResources.ss dottedResources.direction dottedLower dottedResources.upper
      dottedResources.context dottedName.1 tailSource separate tailCompatible dottedObserved
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have dottedProtected : PrintDottedBootProtected (printListTailState tailAuxiliary middle (.atom offset)) point := by
      unfold PrintDottedBootProtected
      rw [dottedStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (dotted.bytes point dottedProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have pair : printRegistersOf out=dottedTailRegisters name headRegisters := by
    rw [dotted.pair]
    unfold dottedTailRegisters
    rw [print_tail_put_character tailPost (BitVec.ofNat 8 249),head.pair]
  have post : PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after :=
    ⟨dotted.returned.trans (print_list_tail_caller_word head tailPost dottedStack resources.ss resources.upper),
      by rw [dotted.stack,dottedStack],pair,dotted.context,dotted.code,
      dotted.segments.trans (tailPost.segments.trans head.segments),
      dotted.direction.trans (tailPost.direction.trans head.direction),
      dotted.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      dotted.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp => (dotted.registers reg notAx notDx notSi notSp).trans
        ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,dotted.queue.trans head.queue,
      by simpa only [dottedListRequests,head.teletype,List.append_assoc] using dotted.teletype⟩
  have eventsSound : events=
      (dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,dottedEventsSound]
    simp only [dottedListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using post,by simpa only [readAl] using eventsSound,
    outHeap,bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),
    bios_execution_observed (bios_until_raw (admitted_until_erases observed)),compatible⟩


end SectorLisp.X86.FirmwareAdmittedDottedListObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedListObservedCurrentDraft.admitted_print_list_dotted_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedDottedListCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft

/-- The actual non-NIL atom tail composes head, five-step tail dispatch,
dotted character/name and closing first return. Only the uniform head IH is assumed. -/
theorem admitted_print_dotted_list_available_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address parentReserve headReserve offset : Nat} {car : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest} {name : List Byte}
    (cell : semantic.data.heap address=some (car,.atom offset)) (lookup : names offset=some name)
    (nonNil : offset ≠ 0) (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (headIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve) (tailAuxiliary closeAuxiliary : Bool) :
    AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers
      (dottedTailRegisters name headRegisters) (dottedListRequests context marker headRequests name) parentReserve := by
  intro origin world resources entry source bounded readAl sameDx initial
  have initialHeadRegisters : putCharacter (printRegistersOf origin) (readByteReg origin .al)=
      putCharacter registers marker := by
    rw [readAl]
    apply put_character_same_dx marker
    exact sameDx
  have actualHeadIH : AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names car
      (putCharacter (printRegistersOf origin) (readByteReg origin .al)) headRegisters headRequests headReserve := by
    simpa only [initialHeadRegisters] using headIH
  obtain ⟨headCount,middle,between,actualHead,headCpu,headRun,head,headHeap,headCompatible⟩ :=
    FirmwareAdmittedListHeadFirstDraft.admitted_print_list_head_available_prefix
      transport availability resources cell entry source headMinimum budget initial actualHeadIH
  have originalName := resources.symbols offset name lookup
  have tailBound : PtrInHeap semantic.data.next (.atom offset) := by
    have bound := originalName.1.bound
    change offset<32768
    omega
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum budget tailAuxiliary
  obtain ⟨tailPrefix,tailCpu,tailBios,tailResources,fullTailPost,tailTarget,tailStack,tailSource,tailCompatible⟩ :=
    FirmwareAdmittedListTailCurrentDraft.compatible_print_tail_resources_execution
      transport resources head headHeap tailBound headMinimum budget tailAuxiliary headCompatible
  have dottedResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have dottedStack := dispatch.2.2.2.2.2.1
  have dottedEntry : (printListTailState tailAuxiliary middle (.atom offset)).ip=140 := by
    simpa only [printListTailTarget,if_neg nonNil] using dispatch.2.2.2.2.1
  have dottedName := dottedResources.symbols offset name lookup
  have dottedLower : 522≤((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat := by
    have lower := dottedResources.lower
    omega
  have separate : offset+name.length<((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat-10 := by
    have extent := dottedName.2
    omega
  obtain ⟨dottedCount,out,after,dottedActual,dottedCpu,dottedBios,dotted,outHeap,dottedObserved,compatible⟩ :=
    FirmwareAdmittedDottedTailCurrentDraft.admitted_print_dotted_tail_available_first_return
      (world := between) transport availability dottedResources.heap dottedResources.code dottedEntry
      dottedResources.cs dottedResources.ss dottedResources.direction dottedLower dottedResources.upper
      dottedResources.context dottedName.1 dispatch.2.2.2.2.2.2 separate closeAuxiliary tailCompatible
  have prefixRun : BiosExecution (headCount+5) origin (printListTailState tailAuxiliary middle (.atom offset)) world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,List.append_nil] using bios_execution_append headRun dispatch.2.1
  have run : BiosExecution ((headCount+5)+dottedCount) origin out world after
      ((dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype) := by
    simpa only [dottedListRequests,List.map_append,List.append_assoc] using bios_execution_append prefixRun dottedBios
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have dottedProtected : PrintDottedBootProtected (printListTailState tailAuxiliary middle (.atom offset)) point := by
      unfold PrintDottedBootProtected
      rw [dottedStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (dotted.bytes point dottedProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have pair : printRegistersOf out=dottedTailRegisters name headRegisters := by
    rw [dotted.pair]
    unfold dottedTailRegisters
    rw [print_tail_put_character tailPost (BitVec.ofNat 8 249),head.pair]
  have post : PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after :=
    ⟨dotted.returned.trans (print_list_tail_caller_word head tailPost dottedStack resources.ss resources.upper),
      by rw [dotted.stack,dottedStack],pair,dotted.context,dotted.code,
      dotted.segments.trans (tailPost.segments.trans head.segments),
      dotted.direction.trans (tailPost.direction.trans head.direction),
      dotted.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      dotted.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp => (dotted.registers reg notAx notDx notSi notSp).trans
        ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,dotted.queue.trans head.queue,
      by simpa only [dottedListRequests,head.teletype,List.append_assoc] using dotted.teletype⟩
  have dottedParent : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      dottedCount (printListTailState tailAuxiliary middle (.atom offset)) out between after
      ((dottedTailRequests context name).map BiosEvent.teletype) := by
    simpa only [dottedStack] using dottedActual
  have actual : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      ((headCount+5)+dottedCount) origin out world after
      ((dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype) := by
    simpa only [printListTailCount,dottedListRequests,List.map_append,List.append_nil,List.append_assoc] using
      (actualHead.append_prefix tailPrefix).append_until dottedParent
  have whole : AdmittedBiosUntil Protected
      (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      ((headCount+5)+dottedCount) origin out world after
      ((dottedListRequests context marker headRequests name).map BiosEvent.teletype) := by
    simpa only [readAl] using actual
  have finalPost : PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context marker headRequests name) origin out world after := by
    simpa only [readAl] using post
  have raw := bios_until_raw (admitted_until_erases whole)
  exact ⟨(headCount+5)+dottedCount,out,after,whole,finalPost,outHeap,
    bios_until_steps (admitted_until_erases whole),raw,bios_execution_observed raw,compatible⟩

end SectorLisp.X86.FirmwareAdmittedDottedListCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedDottedListCurrentDraft.admitted_print_dotted_list_available_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedPrintAtomObservedGoalDraft FirmwareAdmittedCellObservedCurrentDraft
open FirmwareAdmittedProperListObservedCurrentDraft FirmwareAdmittedConsListObservedCurrentDraft FirmwareAdmittedDottedListObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original PrintObjectBudget and
PrintListBudget mutual recursors retain every original reserve/register/request
index and full auxiliary Observed goal. Every branch consumes the original
SAME trace and actual CPU/service cuts; no FirstReturn is inverted. No
restricted availability is needed to prove preservation of a supplied SAME
trace. This does not close the evaluator eight goals/eighteen resource cases. -/
macro "admitted_printer_observed_current_branches" transport:term : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    exact admitted_print_atom_observed_goal $transport lookup
  next =>
    intro address registers outRegisters requests reserve list listIH
    exact admitted_print_cell_observed_goal $transport listIH
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
      before world resources entry source bounded readAl sameDx initial count out after events observed
    have minimum := print_object_budget_lower printed
    have result := admitted_print_list_nil_observed_first_return $transport resources fetched entry source readAl sameDx
      minimum (by omega) printedIH initial observed
    simpa only [properListRequests] using result
  next =>
    intro address head tailAddress marker registers middle outRegisters headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
      initial count out after events observed
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) tailReserve
    have tailBudget := Nat.le_max_right (headReserve+4) tailReserve
    have result := admitted_print_list_cons_observed_first_return $transport resources fetched entry source readAl sameDx
      minimum headBudget tailBudget printedIH remainderIH initial observed
    simpa only [consListRequests] using result
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonNil printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
      initial count out after events observed
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) (tailReserve+2)
    obtain ⟨name,lookup,nonzero,budgetEight,resultEq,requestsEq⟩ := print_atom_budget_shape remainder
    have result := admitted_print_list_dotted_observed_first_return $transport resources fetched entry source readAl sameDx
      lookup nonNil minimum headBudget printedIH initial observed
    simpa only [dottedTailRegisters,dottedListRequests,dottedTailRequests,resultEq,requestsEq,List.append_assoc] using result
))

/-- Universal actual object170 first-return preservation by mutual semantic
induction. The atom/cell/proper/cons/dotted branches discharge every backward
IH. Only independent firmware preservation, concrete code/heap/name/stack
resources and one observed run remain; no machine completion is assumed. -/
theorem admitted_print_object_machine_observed {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => AdmittedPrintListObservedGoal Compatible Protected context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  admitted_printer_observed_current_branches transport

/-- Universal actual list124 first-return preservation. All five mutually
recursive semantic branches discharge their backward goals, transporting
the actual marker/DX, exact raw output, events and full caller/heap frames. -/
theorem admitted_print_list_machine_observed {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    AdmittedPrintListObservedGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => AdmittedPrintListObservedGoal Compatible Protected context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  admitted_printer_observed_current_branches transport

/-- Every finite unannotated object meaning admits a reserve and universal
actual first-return preservation. The proof annotates the semantic derivation
rather than assuming a successful child run or a chosen output endpoint. -/
theorem admitted_print_finite_object_machine_observed {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintObject context semantic names pointer registers outRegisters requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers outRegisters requests reserve ∧
      AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_object_has_budget meaning
  exact ⟨reserve,annotation,admitted_print_object_machine_observed transport annotation⟩

theorem admitted_print_finite_list_machine_observed {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintList context semantic names address marker registers outRegisters requests) :
    ∃ reserve, PrintListBudget context semantic names address marker registers outRegisters requests reserve ∧
      AdmittedPrintListObservedGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_list_has_budget meaning
  exact ⟨reserve,annotation,admitted_print_list_machine_observed transport annotation⟩


end SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft.admitted_print_object_machine_observed
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft.admitted_print_list_machine_observed
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft.admitted_print_finite_object_machine_observed
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterObservedCurrentDraft.admitted_print_finite_list_machine_observed


namespace SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedPrintAtomFirstGoalDraft FirmwareAdmittedCellFirstCurrentDraft
open FirmwareAdmittedProperListCurrentDraft FirmwareAdmittedConsListCurrentDraft FirmwareAdmittedDottedListCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both original semantic budget motives
use the full auxiliary FirstReturn goals. The five constructor handlers discharge
all mutually recursive semantic IHs; restricted actual INT151 availability remains
an explicit environment input. This proves no physical firmware availability and
closes neither the original evaluator eight goals nor its eighteen resource cases. -/
macro "admitted_printer_first_current_branches" transport:ident availability:ident : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    exact admitted_print_atom_available_first_return_goal $transport $availability lookup
  next =>
    intro address registers outRegisters requests reserve list listIH
    exact admitted_print_cell_original_first_return_goal $transport listIH
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
    have minimum := print_object_budget_lower printed
    have result := admitted_print_proper_list_available_first_return_goal $transport $availability
      fetched minimum (Nat.le_refl (headReserve+4)) printedIH false false
    simpa only [properListRequests] using result
  next =>
    intro address head tailAddress marker registers middle outRegisters headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) tailReserve
    have tailBudget := Nat.le_max_right (headReserve+4) tailReserve
    have result := admitted_print_cons_list_available_first_return_goal $transport $availability
      fetched minimum headBudget tailBudget printedIH remainderIH false
    simpa only [consListRequests] using result
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonNil printed remainder printedIH remainderIH
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) (tailReserve+2)
    obtain ⟨name,lookup,nonzero,budgetEight,resultEq,requestsEq⟩ := print_atom_budget_shape remainder
    have result := admitted_print_dotted_list_available_first_return_goal $transport $availability
      fetched lookup nonNil minimum headBudget printedIH false false
    simpa only [dottedTailRegisters,dottedListRequests,dottedTailRequests,resultEq,requestsEq,List.append_assoc] using result
))

theorem admitted_print_object_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ =>
      AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  admitted_printer_first_current_branches transport availability

theorem admitted_print_list_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ =>
      AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  admitted_printer_first_current_branches transport availability

theorem admitted_print_finite_object_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintObject context semantic names pointer registers outRegisters requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers outRegisters requests reserve ∧
      AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_object_has_budget meaning
  exact ⟨reserve,annotation,admitted_print_object_machine_available_first_return transport availability annotation⟩

theorem admitted_print_finite_list_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintList context semantic names address marker registers outRegisters requests) :
    ∃ reserve, PrintListBudget context semantic names address marker registers outRegisters requests reserve ∧
      AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_list_has_budget meaning
  exact ⟨reserve,annotation,admitted_print_list_machine_available_first_return transport availability annotation⟩

end SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft.admitted_print_object_machine_available_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft.admitted_print_list_machine_available_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft.admitted_print_finite_object_machine_available_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterFirstCurrentDraft.admitted_print_finite_list_machine_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsAvailableCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintArgumentsGoalsDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact actual sources: current
printer five-case mutual108 and argument branches44. The full semantic object
refinement is discharged by the real mutual theorem, not a caller assumption.
Restricted firmware availability remains explicit; physical BIOS and original
Apply/evaluator resource closure are not established by this printer theorem. -/
theorem admitted_print_arguments_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    AdmittedPrintArgumentsFirstReturnGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve := by
  apply FirmwareAdmittedPrintArgumentsFirstDraft.admitted_print_arguments_first_return_of_object_refinement
    transport availability
  · intro pointer inputRegisters outputRegisters outputRequests objectReserve annotation
    exact FirmwareAdmittedPrinterFirstCurrentDraft.admitted_print_object_machine_available_first_return
      transport availability annotation
  · exact meaning

theorem admitted_print_finite_arguments_machine_available_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintArguments context semantic names arguments first registers outRegisters requests) :
    ∃ reserve, PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve ∧
      AdmittedPrintArgumentsFirstReturnGoal Compatible Protected context semantic names arguments first
        registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_arguments_has_budget meaning
  exact ⟨reserve,annotation,admitted_print_arguments_machine_available_first_return transport availability annotation⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsAvailableCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsAvailableCurrentDraft.admitted_print_arguments_machine_available_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsAvailableCurrentDraft.admitted_print_finite_arguments_machine_available_first_return


namespace SectorLisp.X86.FirmwareAdmittedPrinterPairCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedPrintGoalsDraft
open FirmwareAdmittedPrinterFirstCurrentDraft FirmwareAdmittedPrinterObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The two independent semantic mutual
proofs combine at the same original budget indices. Availability is needed only
for construction; Observed consumes the SAME supplied trace. No inverse. -/
theorem admitted_print_object_machine_original_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    AdmittedPrintObjectFirstReturnGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve ∧
    AdmittedPrintObjectObservedGoal Compatible Protected context semantic names pointer registers outRegisters requests reserve :=
  ⟨admitted_print_object_machine_available_first_return transport availability meaning,
    admitted_print_object_machine_observed transport meaning⟩

theorem admitted_print_list_machine_original_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    AdmittedPrintListFirstReturnGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve ∧
    AdmittedPrintListObservedGoal Compatible Protected context semantic names address marker registers outRegisters requests reserve :=
  ⟨admitted_print_list_machine_available_first_return transport availability meaning,
    admitted_print_list_machine_observed transport meaning⟩

end SectorLisp.X86.FirmwareAdmittedPrinterPairCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrinterPairCurrentDraft.admitted_print_object_machine_original_pair
#print axioms SectorLisp.X86.FirmwareAdmittedPrinterPairCurrentDraft.admitted_print_list_machine_original_pair


namespace SectorLisp.X86.FirmwareAdmittedPrintArgumentsCompleteCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedPrintArgumentsGoalsDraft FirmwareAdmittedTeletypeAvailabilityDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual providers: printer
Observed mutual110, First mutual108, argument Observed branches42 and
finite First44. Both uniform semantic object dependencies are discharged by
those real current mutual proofs. This printer result does not yet prove the
original Apply PRINT resource case or global eight-goal/binary refinement. -/
theorem admitted_print_arguments_machine_observed
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    AdmittedPrintArgumentsObservedGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve := by
  apply FirmwareAdmittedPrintArgumentsObservedCurrentDraft.admitted_print_arguments_observed_of_object_refinement transport
  · intro pointer inputRegisters outputRegisters outputRequests objectReserve annotation
    exact FirmwareAdmittedPrinterObservedCurrentDraft.admitted_print_object_machine_observed transport annotation
  · exact meaning

theorem admitted_print_arguments_machine_first_and_observed
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    AdmittedPrintArgumentsFirstReturnGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve ∧
    AdmittedPrintArgumentsObservedGoal Compatible Protected context semantic names arguments first
      registers outRegisters requests reserve :=
  ⟨FirmwareAdmittedPrintArgumentsAvailableCurrentDraft.admitted_print_arguments_machine_available_first_return
      transport availability meaning,
    admitted_print_arguments_machine_observed transport meaning⟩

theorem admitted_print_finite_arguments_machine_first_and_observed
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintArguments context semantic names arguments first registers outRegisters requests) :
    ∃ reserve, PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve ∧
      AdmittedPrintArgumentsFirstReturnGoal Compatible Protected context semantic names arguments first
        registers outRegisters requests reserve ∧
      AdmittedPrintArgumentsObservedGoal Compatible Protected context semantic names arguments first
        registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_arguments_has_budget meaning
  obtain ⟨firstGoal,observedGoal⟩ := admitted_print_arguments_machine_first_and_observed transport availability annotation
  exact ⟨reserve,annotation,firstGoal,observedGoal⟩

end SectorLisp.X86.FirmwareAdmittedPrintArgumentsCompleteCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCompleteCurrentDraft.admitted_print_arguments_machine_observed
#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCompleteCurrentDraft.admitted_print_arguments_machine_first_and_observed
#print axioms SectorLisp.X86.FirmwareAdmittedPrintArgumentsCompleteCurrentDraft.admitted_print_finite_arguments_machine_first_and_observed


namespace SectorLisp.X86.FirmwareAdmittedApplyPrintSpareFirstCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real current providers: ApplyPRINT
genuine8 source79 and complete finite159 First44. The original PrintEffectStack
certificate, allowance, full runtime/spare resources and raw AX result are
retained. Genuine SAME Until is constructed before any forward model erasure.
No RawFirmwareEnvironment or successful printer result is a premise. -/
theorem admitted_apply_runtime_print_spare_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {context : PrintContext} {semantic output : RuntimeEvalState} {before : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events : List BiosEvent}
    {reserve allowance : Nat}
    (certificate : PrintEffectStack context semantic arguments first callerEnvironment output result events reserve)
    (fits : reserve≤allowance)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.eval.data.next arguments)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false) (bx : before.regs .bx=2)
    (contextRep : PrintContextRep context before)
    (lower : 512+allowance≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (limitFloor : limit<(before.regs .sp).toNat-allowance)
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-allowance)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (initial : Compatible before semantic.eval.world) :
    ∃ count out,
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out semantic.eval.world output.eval.world events ∧
      Compatible out output.eval.world := by
  have ordered := rep.spare.ordered
  cases certificate with
  | @realized registers requests result reserve budget resultWord resultBound =>
    have actualLower : 512+reserve≤(before.regs .sp).toNat := by omega
    have actualSeparate : semantic.finish<(before.regs .sp).toNat-reserve := by omega
    have actualFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<(before.regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      have bound := fields symbol car cdr defined
      omega
    have resources := runtime_rep_print_resources rep.runtime code cs ss direction bx contextRep
      actualLower upper (Nat.le_of_lt actualSeparate)
    obtain ⟨entryActual,entryPost,entryRuntime,entryCpu,entryBios,entryCompatible⟩ :=
      FirmwareAdmittedApplyPrintPrefixCurrentDraft.admitted_apply_print_eight_prefix transport
        rep.runtime.evaluation cell operatorWord argumentsWord code entry false (Nat.le_refl _) initial
    have entryRep := runtime_spare_readonly_rep rep entryPost.representation entryPost.memory entryPost.segments
    have prepared := print_builtin_entry_resources resources entryPost
    have marker : (printBuiltinEntry false before).regs .si=encodePtr arguments :=
      (entryPost.registers .si (by decide)).trans argumentsWord
    have pair : printRegistersOf (printBuiltinEntry false before)=
        PrintRegisters.mk (BitVec.ofNat 16 28) (encodePtr callerEnvironment) := by
      unfold printRegistersOf
      rw [entryPost.registers .ax (by decide),entryPost.registers .dx (by decide),operatorWord,environmentWord]
      exact congrArg (fun ax => PrintRegisters.mk ax (encodePtr callerEnvironment)) (by decide)
    obtain ⟨count,out,after,printerUntil,post,heap,cpu,bios,observation,compatible⟩ :=
      FirmwareAdmittedPrintArgumentsAvailableCurrentDraft.admitted_print_arguments_machine_available_first_return
        transport availability budget (printBuiltinEntry false before) semantic.eval.world prepared
        entryPost.entry marker entryPost.firstWord argumentsBound entryPost.firstBound pair entryCompatible
    have parentPrinter : AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count (printBuiltinEntry false before) out semantic.eval.world after (requests.map BiosEvent.teletype) := by
      simpa only [entryPost.registers .sp (by decide)] using printerUntil
    have whole : AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (8+count) before out semantic.eval.world after (requests.map BiosEvent.teletype) := by
      simpa only [List.nil_append] using entryActual.append_until parentPrinter
    have entryFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      rw [entryPost.registers .sp (by decide)]
      exact actualFields symbol car cdr defined
    have entrySeparate : semantic.finish<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      rw [entryPost.registers .sp (by decide)]
      exact actualSeparate
    have entryLimit : limit<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      rw [entryPost.registers .sp (by decide)]
      omega
    have represented := runtime_print_spare_rep entryRep post prepared.upper entryFields entryLimit
    have callee := print_arguments_apply_post entryPost.representation post prepared.ss prepared.upper
      entryFields resultWord resultBound
    have complete := apply_tail_apply_post_compose (print_builtin_entry_tail_frame entryPost) callee upper
    have run : BiosExecution (8+count) before out semantic.eval.world after (requests.map BiosEvent.teletype) := by
      simpa only [List.nil_append] using bios_execution_append entryBios bios
    have worldEq : after=(printedState semantic.eval requests).world := by
      have queue := post.queue
      have teletype := post.teletype
      cases after with
      | mk keys output =>
        change keys=semantic.eval.world.keys at queue
        change output=semantic.eval.world.teletype++requests at teletype
        change BiosWorld.mk keys output=BiosWorld.mk semantic.eval.world.keys (semantic.eval.world.teletype++requests)
        rw [queue,teletype]
    rw [worldEq] at whole run compatible
    exact ⟨8+count,out,whole,complete,represented,
      bios_until_steps (admitted_until_erases whole),run,compatible⟩


end SectorLisp.X86.FirmwareAdmittedApplyPrintSpareFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrintSpareFirstCurrentDraft.admitted_apply_runtime_print_spare_first_return


namespace SectorLisp.X86.FirmwareAdmittedRuntimePrintFirstCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedApplyPrintSpareFirstCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original contextual First12
is retained. Original PrintStackFits covers the max16 policy allowance; all
machine resources come from the original uniform parent. No child IH is used. -/
theorem admitted_runtime_apply_print_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom 28) arguments environment result events := by
  intro before parent invariant initial
  obtain ⟨reserve,certificate,bounded⟩ := fits
  have spare := parent.room.spare
  have floor : limit<(before.regs .sp).toNat-max 16 (policy.printReserve semantic arguments) := by omega
  have word : before.regs .ax=28 := by
    exact parent.functionWord.trans (by decide)
  obtain ⟨count,out,whole,post,represented,cpu,bios,compatible⟩ :=
    admitted_apply_runtime_print_spare_first_return transport availability certificate
      (Nat.le_trans bounded (Nat.le_max_right _ _)) fetched parent.argumentsBound parent.representation
      parent.code parent.cs parent.ss parent.direction parent.bx
      (runtime_call_print_context parent.toRuntimeCallPre) parent.room.lower parent.room.upper floor
      parent.room.atomic word parent.argumentsWord parent.environmentWord parent.entry initial
  exact ⟨count,out,output.eval.world,events,whole,post,represented,rfl,rfl,cpu,bios,compatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimePrintFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimePrintFirstCurrentDraft.admitted_runtime_apply_print_first_return_goal


namespace SectorLisp.X86.FirmwareAdmittedApplyPrintObservedCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual eight CPU edges and full
finite159 Observed are extracted from the same original admitted trace. Raw
AX result, entire printer/Apply post and exact world/events are conclusions;
no firmware availability or successful machine child is a premise. -/
private theorem print_current_observed_world {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {reserve : Nat} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {after : BiosWorld}
    (post : PrintArgumentsReturnPost context reserve registers requests before out semantic.world after) :
    after=(printedState semantic requests).world := by
  have queue := post.queue
  have teletype := post.teletype
  cases after with
  | mk keys output =>
    change keys=semantic.world.keys at queue
    change output=semantic.world.teletype++requests at teletype
    change BiosWorld.mk keys output=BiosWorld.mk semantic.world.keys (semantic.world.teletype++requests)
    rw [queue,teletype]


theorem admitted_apply_print_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first rest callerEnvironment result : Ptr} {outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve count : Nat} {before out : State}
    {after : BiosWorld} {events : List BiosEvent}
    (meaning : PrintArgumentsBudget context semantic names arguments first
      ⟨BitVec.ofNat 16 28,encodePtr callerEnvironment⟩ outRegisters requests reserve)
    (rep : EvalMemoryRep semantic before) (resources : PrintMachineResources context semantic names reserve before)
    (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.data.next arguments)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (resultWord : outRegisters.ax=encodePtr result) (resultBound : PtrInHeap semantic.data.next result)
    (initial : Compatible before semantic.world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.world after events) :
    PrintArgumentsReturnPost context reserve outRegisters requests before out semantic.world after ∧
    ApplyProcedurePost semantic (printedState semantic requests) before out result ∧
    events=requests.map BiosEvent.teletype ∧ after=(printedState semantic requests).world ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out semantic.world after events ∧
    Compatible out after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,remaining,cost,tail,entryPost,prefixCpu,prefixBios,entryActual,entryCompatible⟩ :=
    FirmwareAdmittedApplyPrintObservedPrefixCurrentDraft.admitted_apply_print_bounded_until_entry
      transport rep cell operatorWord argumentsWord resources.code entry (Nat.le_refl _) excluded initial observed
  have prepared := print_builtin_entry_resources resources entryPost
  have marker : (printBuiltinEntry auxiliary before).regs .si=encodePtr arguments :=
    (entryPost.registers .si (by decide)).trans argumentsWord
  have pair : printRegistersOf (printBuiltinEntry auxiliary before)=
      PrintRegisters.mk (BitVec.ofNat 16 28) (encodePtr callerEnvironment) := by
    unfold printRegistersOf
    rw [entryPost.registers .ax (by decide),entryPost.registers .dx (by decide),operatorWord,environmentWord]
    exact congrArg (fun ax => PrintRegisters.mk ax (encodePtr callerEnvironment)) (by decide)
  have printerObserved : AdmittedBiosUntil Protected
      (fun current => ((printBuiltinEntry auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printBuiltinEntry auxiliary before) out semantic.world after events := by
    simpa only [entryPost.registers .sp (by decide)] using tail
  obtain ⟨printerPost,eventSound,heap,printerCpu,printerBios,printerObservation,printerCompatible⟩ :=
    FirmwareAdmittedPrintArgumentsCompleteCurrentDraft.admitted_print_arguments_machine_observed
      transport meaning (printBuiltinEntry auxiliary before) semantic.world prepared
      entryPost.entry marker entryPost.firstWord argumentsBound entryPost.firstBound pair entryCompatible
      remaining out after events printerObserved
  have post := print_builtin_arguments_return entryPost printerPost
  have complete := print_arguments_apply_post rep post resources.ss resources.upper fields resultWord resultBound
  exact ⟨post,complete,eventSound,print_current_observed_world post,
    bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),printerCompatible⟩


end SectorLisp.X86.FirmwareAdmittedApplyPrintObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrintObservedCurrentDraft.admitted_apply_print_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedApplyPrintSpareObservedCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original finite PrintEffectStack
and actual uniform allowance retain the full inclusive spare suffix. The
actual Apply Observed proof supplies the full return post; pure spare-frame
calibration needs no RawFirmwareAssumptions or machine endpoint premise. -/
theorem admitted_apply_runtime_print_spare_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {semantic output : RuntimeEvalState} {before out : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events actualEvents : List BiosEvent}
    {reserve allowance count : Nat} {after : BiosWorld}
    (certificate : PrintEffectStack context semantic arguments first callerEnvironment output result events reserve)
    (fits : reserve≤allowance)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.eval.data.next arguments)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false) (bx : before.regs .bx=2)
    (contextRep : PrintContextRep context before)
    (lower : 512+allowance≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (limitFloor : limit<(before.regs .sp).toNat-allowance)
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-allowance)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (initial : Compatible before semantic.eval.world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.eval.world after actualEvents) :
    ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
    actualEvents=events ∧ after=output.eval.world ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out semantic.eval.world after actualEvents ∧
    (∃ registers requests, events=requests.map BiosEvent.teletype ∧
      PrintArgumentsReturnPost context reserve registers requests before out semantic.eval.world after) ∧
    Compatible out after := by
  have ordered := rep.spare.ordered
  cases certificate with
  | @realized registers requests result reserve budget resultWord resultBound =>
    have actualLower : 512+reserve≤(before.regs .sp).toNat := by omega
    have actualSeparate : semantic.finish<(before.regs .sp).toNat-reserve := by omega
    have actualFloor : limit<(before.regs .sp).toNat-reserve := by omega
    have actualFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<(before.regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      have bound := fields symbol car cdr defined
      omega
    have resources := runtime_rep_print_resources rep.runtime code cs ss direction bx contextRep actualLower upper
      (Nat.le_of_lt actualSeparate)
    obtain ⟨post,complete,eventSound,worldEq,cpu,bios,compatible⟩ :=
      FirmwareAdmittedApplyPrintObservedCurrentDraft.admitted_apply_print_observed_first_return
        transport budget rep.runtime.evaluation resources cell argumentsBound operatorWord
        argumentsWord environmentWord entry actualFields resultWord resultBound initial observed
    have represented := runtime_print_spare_rep rep post upper actualFields actualFloor
    exact ⟨complete,represented,eventSound,worldEq,cpu,bios,⟨registers,requests,rfl,post⟩,compatible⟩


end SectorLisp.X86.FirmwareAdmittedApplyPrintSpareObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrintSpareObservedCurrentDraft.admitted_apply_runtime_print_spare_observed_first_return


namespace SectorLisp.X86.FirmwareAdmittedRuntimePrintObservedCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplyPrintSpareObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. This is the exact original
contextual Apply Observed7, using its unrestricted final count/world/events
and original uniform initial parent. No child or RawFirmwareEnvironment input. -/
theorem admitted_runtime_apply_print_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    AdmittedRuntimeApplyObservedGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom 28) arguments environment result events := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨reserve,certificate,bounded⟩ := fits
  have spare := parent.room.spare
  have floor : limit<(before.regs .sp).toNat-max 16 (policy.printReserve semantic arguments) := by omega
  have word : before.regs .ax=28 := by
    exact parent.functionWord.trans (by decide)
  obtain ⟨post,represented,eventSound,worldEq,cpu,bios,frame,compatible⟩ :=
    admitted_apply_runtime_print_spare_observed_first_return transport certificate
      (Nat.le_trans bounded (Nat.le_max_right _ _)) fetched parent.argumentsBound parent.representation
      parent.code parent.cs parent.ss parent.direction parent.bx
      (runtime_call_print_context parent.toRuntimeCallPre) parent.room.lower parent.room.upper floor
      parent.room.atomic word parent.argumentsWord parent.environmentWord parent.entry initial observed
  exact ⟨post,represented,eventSound,worldEq,cpu,bios,compatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimePrintObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimePrintObservedCurrentDraft.admitted_runtime_apply_print_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedRuntimePrintOriginalPairCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedRuntimePrintFirstCurrentDraft
open FirmwareAdmittedRuntimePrintObservedCurrentDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both exact original Apply goals
are proved for PRINT with original kind/fetch/fit premises and no recursive
IH. First constructs genuine8+finite159; Observed follows the same original
trace independently. Physical firmware availability remains an explicit input. -/
private theorem print_current_kind_symbol {symbol : Nat}
    (kind : AssemblyLisp.builtinKind symbol=.print) : symbol=28 := by
  unfold AssemblyLisp.builtinKind at kind
  split at kind
  · cases kind
  · split at kind
    · cases kind
    · split at kind
      · assumption
      · split at kind
        · cases kind
        · split at kind
          · cases kind
          · split at kind
            · cases kind
            · split at kind <;> cases kind


theorem admitted_runtime_apply_print_kind_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom symbol) arguments environment result events ∧
    AdmittedRuntimeApplyObservedGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom symbol) arguments environment result events := by
  have same := print_current_kind_symbol kind
  subst symbol
  exact ⟨admitted_runtime_apply_print_first_return_goal transport availability fits fetched,
    admitted_runtime_apply_print_observed_goal transport fits fetched⟩

end SectorLisp.X86.FirmwareAdmittedRuntimePrintOriginalPairCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimePrintOriginalPairCurrentDraft.admitted_runtime_apply_print_kind_original_goal_pair


namespace SectorLisp.X86.FirmwareAdmittedPrintResourceCurrentDraft

open AssemblyConcrete AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTeletypeAvailabilityDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original resource case18:
kind, fetched first argument and PrintStackFits, original max16 allowance.
No recursive IH or extra capacity/frame/count/endpoint premise is introduced. -/
theorem print_resource_constructor_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom symbol) arguments environment result events ∧
    AdmittedRuntimeApplyObservedGoal Compatible Protected semantic output limit
      (max 16 (policy.printReserve semantic arguments)) (.atom symbol) arguments environment result events :=
  FirmwareAdmittedRuntimePrintOriginalPairCurrentDraft.admitted_runtime_apply_print_kind_original_goal_pair
    transport availability kind fetched fits

end SectorLisp.X86.FirmwareAdmittedPrintResourceCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrintResourceCurrentDraft.print_resource_constructor_original_goal_pair

