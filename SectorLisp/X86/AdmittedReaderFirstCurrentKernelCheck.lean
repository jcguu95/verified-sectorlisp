import SectorLisp.X86.AdmittedReaderWorldKernelCheck
import SectorLisp.X86.AdmittedReaderTokenSpareKernelCheck
import SectorLisp.X86.AdmittedPrintOriginalResourceKernelCheck
import SectorLisp.X86.AdmittedTokenCurrentKernelCheck
import SectorLisp.AssemblyRead
import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.AdmittedApplyPrintPrefixKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedCpuGcLeafKernelCheck
import SectorLisp.X86.AdmittedEvlisConsKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.AdmittedSpCutKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.ApplyRuntimePrintSpareBios
import SectorLisp.X86.ApplyRuntimePrintSpareObserved
import SectorLisp.X86.AssemblyReaderRep
import SectorLisp.X86.BiosExecutionInversion
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.GetListCons
import SectorLisp.X86.GetListConsWholeExecution
import SectorLisp.X86.GetListDispatch
import SectorLisp.X86.GetListHeadReturnBridge
import SectorLisp.X86.GetListNilWholeExecution
import SectorLisp.X86.GetListObjectEntryResources
import SectorLisp.X86.GetListObjectPrelude
import SectorLisp.X86.GetListObjectReaderEntry
import SectorLisp.X86.GetListReaderPrefix
import SectorLisp.X86.GetListReaderPrefixReturn
import SectorLisp.X86.GetListReaderSpareBudgetPrefix
import SectorLisp.X86.GetListTailEntryResources
import SectorLisp.X86.GetListTailProcedureBridge
import SectorLisp.X86.GetListTokenCallerFrames
import SectorLisp.X86.GetListTokenDispatchBridge
import SectorLisp.X86.GetListTokenEntryResources
import SectorLisp.X86.GetListTokenPrelude
import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetObjectAtomResourceBase
import SectorLisp.X86.GetObjectDispatch
import SectorLisp.X86.GetObjectReaderPrefix
import SectorLisp.X86.GetObjectReaderPrefixReturn
import SectorLisp.X86.GetObjectTokenCallerFrames
import SectorLisp.X86.GetObjectTokenEntryResources
import SectorLisp.X86.GetTokenEchoLowerFrame
import SectorLisp.X86.GetTokenEchoPost
import SectorLisp.X86.GetTokenEchoPrelude
import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenIteration
import SectorLisp.X86.GetTokenKeyboardFrames
import SectorLisp.X86.GetTokenLoopDispatch
import SectorLisp.X86.GetTokenLoopResources
import SectorLisp.X86.GetTokenReturn
import SectorLisp.X86.GetTokenScanFinish
import SectorLisp.X86.GetTokenScanForward
import SectorLisp.X86.GetTokenStoreTail
import SectorLisp.X86.InternCandidate
import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternCandidateReload
import SectorLisp.X86.InternCandidateSkip
import SectorLisp.X86.InternCandidateSkipBudget
import SectorLisp.X86.InternCompareCallerHead
import SectorLisp.X86.InternCopyFrames
import SectorLisp.X86.InternCopyReturn
import SectorLisp.X86.InternMismatch
import SectorLisp.X86.InternMismatchPrelude
import SectorLisp.X86.InternMissingReturn
import SectorLisp.X86.InternMissingSearch
import SectorLisp.X86.InternPreparation
import SectorLisp.X86.InternPreparationRep
import SectorLisp.X86.InternProcedure
import SectorLisp.X86.InternReaderReturn
import SectorLisp.X86.InternReaderSpareBytes
import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternScanLoop
import SectorLisp.X86.InternScanStep
import SectorLisp.X86.InternScanSuffix
import SectorLisp.X86.InternSearchFrames
import SectorLisp.X86.InternSites
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.KeyboardContextTransportKernelCheck
import SectorLisp.X86.ListMachineWholePrefix
import SectorLisp.X86.PrintArgumentsCrExecution
import SectorLisp.X86.PrintArgumentsDispatch
import SectorLisp.X86.PrintArgumentsEvalMemory
import SectorLisp.X86.PrintArgumentsMachineForward
import SectorLisp.X86.PrintArgumentsNonempty
import SectorLisp.X86.PrintArgumentsObserved
import SectorLisp.X86.PrintAtomBoundedUntil
import SectorLisp.X86.PrintAtomCallObservedSegment
import SectorLisp.X86.PrintAtomObservedFirstReturn
import SectorLisp.X86.PrintAtomObservedGoal
import SectorLisp.X86.PrintAtomProcedure
import SectorLisp.X86.PrintAtomReturn
import SectorLisp.X86.PrintAtomSites
import SectorLisp.X86.PrintCellEntry
import SectorLisp.X86.PrintCellObserved
import SectorLisp.X86.PrintCharacterBios
import SectorLisp.X86.PrintCharacterFirstReturn
import SectorLisp.X86.PrintDottedAtomObserved
import SectorLisp.X86.PrintDottedCharacterObserved
import SectorLisp.X86.PrintDottedPrelude
import SectorLisp.X86.PrintDottedTailObserved
import SectorLisp.X86.PrintListCloseObserved
import SectorLisp.X86.PrintListConsCompletion
import SectorLisp.X86.PrintListConsObserved
import SectorLisp.X86.PrintListDottedCompletion
import SectorLisp.X86.PrintListDottedObserved
import SectorLisp.X86.PrintListNilCompletion
import SectorLisp.X86.PrintListNilObserved
import SectorLisp.X86.PrintListTailObserved
import SectorLisp.X86.PrintMachineForward
import SectorLisp.X86.PrintMachineGoals
import SectorLisp.X86.PrintMachineObserved
import SectorLisp.X86.PrintNameEmptyFirstReturn
import SectorLisp.X86.PrintNameFrames
import SectorLisp.X86.PrintNameHead
import SectorLisp.X86.PrintNameHeadObserved
import SectorLisp.X86.PrintNameObservedFirstReturn
import SectorLisp.X86.PrintObservedGoals
import SectorLisp.X86.PrintPutCharacterObserved
import SectorLisp.X86.PutCharCrBoundedUntil
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharProcedureFrames
import SectorLisp.X86.ReaderMachineConsBranch
import SectorLisp.X86.ReaderMachineRealization
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.RuntimeUniformIoBios
import SectorLisp.X86.StringData
import SectorLisp.X86.TokenDecisionStages
import SectorLisp.X86.TokenIterationEvents
import SectorLisp.X86.TokenScanDelimiter
import SectorLisp.X86.TokenScanSavedCharacter

/- SOURCE_ONLY: original three Reader finite-resource First motives, full five constructors. Independent keyboard/teletype availability, actual current PRINT24 lower providers; no reader-success oracle; root own remote host LSP only. -/







#print axioms SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft.admitted_prefix_actual_bios
#print axioms SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft.assembly_reader_scan_return_original_world_rep




#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft.read_token_return_original_spare_bytes
#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft.read_token_dispatch_original_spare_bytes



namespace SectorLisp.X86.FirmwareAdmittedGetListCallerCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. The actual CALL targets86 and saves291.
No scanner result, BIOS witness or successful reader execution is assumed. -/
theorem get_list_token_call_outside {before : State} (entry : before.ip=288)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (getListTokenCall before) := by
  intro point outside
  apply get_list_token_call_byte_frame entry ss lower upper
  rcases outside with below | above
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem admitted_get_list_token_call_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish ceiling : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10)
    (zero : readByteReg before .bh=0)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getListTokenCall before) world world [] ∧
    GetListTokenEntryPost semantic before (getListTokenCall before) records finish world ∧
    RuntimeCore.Step before (getListTokenCall before) ∧
    OutsideInterpreterWriteFrame before (getListTokenCall before) ∧
    Compatible (getListTokenCall before) world := by
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss
    lower upper fields tableSeparate zero world
  have runtime : RuntimeCore.Step before (getListTokenCall before) :=
    ⟨false,get_list_token_call_step code entry false⟩
  have frame := get_list_token_call_outside entry ss (by omega) upper
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getListTokenCall before) world world [] :=
    .cpu active runtime frame (.zero _ _)
  exact ⟨actualPrefix,prepared,runtime,frame,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListCallerCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListCallerCurrentDraft.get_list_token_call_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGetListCallerCurrentDraft.admitted_get_list_token_call_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListDispatchCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. Actual CMP291/JE293 are constructed directly from their
closed byte certificates. Neither ZF nor a desired371/295 endpoint is assumed. -/
theorem admitted_get_list_dispatch_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=291)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getListDispatch before) world world [] ∧
    RuntimeCodeLoaded (getListDispatch before) ∧
    GetListDispatchPost before (getListDispatch before) ∧ Compatible (getListDispatch before) world := by
  have compareIp : (getListCompare before).ip=293 := by change before.ip+2=293; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (getListCompare before) := code
  have first : FullCore.step before=some (getListCompare before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 41))))
      (length := 2) code 291 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (getListCompare before)=some (getListDispatch before) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 76)))
      (length := 2) compareCode 293 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have frame1 : OutsideInterpreterWriteFrame before (getListCompare before) := by
    intro point outside
    rfl
  have frame2 : OutsideInterpreterWriteFrame (getListCompare before) (getListDispatch before) := by
    intro point outside
    change (execute (.branch .equal (BitVec.ofNat 16 76)) 2 (getListCompare before)).memory point=_
    simp only [execute]
    split <;> rfl
  have compareSp : (getListCompare before).regs .sp=before.regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((getListCompare before).regs .sp).toNat := by rw [compareSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getListDispatch before) world world [] :=
    .cpu active0 ⟨false,ArchitectureCore.full_step_all_choices first false⟩ frame1
      (.cpu active1 ⟨false,ArchitectureCore.full_step_all_choices second false⟩ frame2 (.zero _ _))
  have full := get_list_dispatch_execution code entry world
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListDispatchCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListDispatchCurrentDraft.admitted_get_list_dispatch_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListHeadCallerCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. The actual CALL targets185 and saves298.
No scanner result, BIOS witness or successful reader execution is assumed. -/
theorem get_list_object_call_outside {before : State} (entry : before.ip=295)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (getListObjectCall before) := by
  intro point outside
  apply get_list_object_call_byte_frame entry ss lower upper
  rcases outside with below | above
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem admitted_get_list_object_call_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish ceiling scratch : Nat} {token : List Byte}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295)
    (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-2)
    (tableSeparate : finish<(before.regs .sp).toNat-2)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getListObjectCall before) world world [] ∧
    GetListObjectEntryPost semantic before (getListObjectCall before) scratch token records finish world ∧
    RuntimeCore.Step before (getListObjectCall before) ∧
    OutsideInterpreterWriteFrame before (getListObjectCall before) ∧
    Compatible (getListObjectCall before) world := by
  have prepared := get_list_object_entry_resources rep tokenRep scan code entry high cs ss
    lower upper fields tableSeparate world
  have runtime : RuntimeCore.Step before (getListObjectCall before) :=
    ⟨false,get_list_object_call_step code entry false⟩
  have frame := get_list_object_call_outside entry ss (by omega) upper
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getListObjectCall before) world world [] :=
    .cpu active runtime frame (.zero _ _)
  exact ⟨actualPrefix,prepared,runtime,frame,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListHeadCallerCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListHeadCallerCurrentDraft.get_list_object_call_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGetListHeadCallerCurrentDraft.admitted_get_list_object_call_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListTailCallerCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/-- The intrinsic frame of one actual low stack store, including both bytes. -/
theorem get_list_low_stack_store_outside {before : State} {value : Word}
    (ss : before.segments .ss=0x7c0) (lower : 2≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    ∀ point : Address, (point.toNat<31744 ∨ 97280≤point.toNat) →
      write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) value point=
      before.memory point := by
  intro point outside
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 lower
  have target : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  apply write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
    (lower := 31744+((before.regs .sp).toNat-2)) (upper := 31744+(before.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega)
  rcases outside with below | above
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/- NONIMPORT / SOURCE_ONLY. The two stack stores are constructed separately.
The full original tail entry post retains saved head, return302, registers,
ordered name table, token-scan resources and the current BIOS world. -/
theorem admitted_get_list_tail_call_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {head : Ptr} {records : List (Nat × List Byte)} {finish ceiling : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=298)
    (headWord : before.regs .ax=encodePtr head) (headBound : PtrInHeap semantic.data.next head)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 526≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-14)
    (tableSeparate : finish<(before.regs .sp).toNat-14) (zero : readByteReg before .bh=0)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getListTailCall before) world world [] ∧
    GetListTailEntryPost semantic before (getListTailCall before) head records finish world ∧
    Compatible (getListTailCall before) world := by
  have prepared := get_list_tail_entry_resources rep scan code entry headWord headBound forward cs es ss
    lower upper fields tableSeparate zero world
  have savedStack : ((getListSaveHead before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    change (before.regs .sp-2).toNat=_
    exact word_decrement_toNat _ 2 (by omega)
  have savedLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode : RuntimeCodeLoaded (getListSaveHead before) :=
    push_runtime_loaded code savedLayout (.reg .ax) 1
  have savedEntry : (getListSaveHead before).ip=299 := by
    change before.ip+1=299
    rw [entry]
    rfl
  have first : RuntimeCore.Step before (getListSaveHead before) :=
    ⟨false,get_list_site_step code .saveHead entry false⟩
  have second : RuntimeCore.Step (getListSaveHead before) (getListTailCall before) :=
    ⟨false,get_list_site_step savedCode .tailCall savedEntry false⟩
  have firstFrame : OutsideInterpreterWriteFrame before (getListSaveHead before) := by
    intro point outside
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
      (before.regs .ax) point=before.memory point
    exact get_list_low_stack_store_outside ss (by omega) upper point outside
  have secondFrame : OutsideInterpreterWriteFrame (getListSaveHead before) (getListTailCall before) := by
    intro point outside
    change write16 (getListSaveHead before).memory
      (physical ((getListSaveHead before).segments .ss) ((getListSaveHead before).regs .sp-2))
      ((getListSaveHead before).ip+3) point=(getListSaveHead before).memory point
    exact get_list_low_stack_store_outside (before := getListSaveHead before) ss
      (by rw [savedStack]; omega) (by rw [savedStack]; omega) point outside
  have actual : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getListTailCall before) world world [] :=
    .cpu (by omega) first firstFrame
      (.cpu (by rw [savedStack]; omega) second secondFrame (.zero _ _))
  exact ⟨actual,prepared,actual.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListTailCallerCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTailCallerCurrentDraft.get_list_low_stack_store_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGetListTailCallerCurrentDraft.admitted_get_list_tail_call_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListConsCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. The actual302 jump is prefixed to the shared
seven-step admitted POP/Cons procedure. The same original allocation post is
calibrated only after this genuine eight-step first-return is constructed. -/
theorem admitted_get_list_cons_eight_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {head tail : Ptr} {world : BiosWorld}
    (rep : EvalMemoryRep semantic before) (savedHead : loadWord before .ss (before.regs .sp)=encodePtr head)
    (tailWord : before.regs .ax=encodePtr tail)
    (headBound : PtrInHeap semantic.data.next head) (tailBound : PtrInHeap semantic.data.next tail)
    (code : RuntimeCodeLoaded before) (entry : before.ip=302) (room : semantic.data.next+1<8192)
    (bx : before.regs .bx=2) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (initial : Compatible before world) :
    AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat+2<(st.regs .sp).toNat)
      8 before (getListCons before) world world [] ∧
    GetListConsPost semantic before (getListCons before) head tail ∧
    ArchitectureCore.Steps 8 before (getListCons before) ∧
    BiosExecution 8 before (getListCons before) world world [] ∧ Compatible (getListCons before) world := by
  have joinedRep : EvalMemoryRep semantic (getListJoin before) := by
    refine ⟨?_,?_,rep.cache⟩
    · refine ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr found
      simpa only [MachineCell,loadWord,getListJoin,setIp] using rep.heap.encoded address car cdr found
    · simpa only [AtomicFieldsRep,MachineCell,loadWord,getListJoin,setIp] using rep.atomic
  have joinedCode : RuntimeCodeLoaded (getListJoin before) := by
    simpa only [RuntimeCodeLoaded,getListJoin,setIp] using code
  have joinedEntry : (getListJoin before).ip=239 := by
    change before.ip+2+BitVec.ofNat 16 65471=239
    rw [entry]
    rfl
  have first : RuntimeCore.Step before (getListJoin before) := by
    refine ⟨false,?_⟩
    have step := get_list_site_step code .join entry false
    have displacement : signedByte 191=BitVec.ofNat 16 65471 := by decide
    simpa only [getListSiteInstruction,getListSiteLength,RuntimeCore.execute,displacement,getListJoin] using step
  have frame : OutsideInterpreterWriteFrame before (getListJoin before) := by
    intro point outside
    rfl
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat+2<(st.regs .sp).toNat)
      1 before (getListJoin before) world world [] := .cpu (by omega) first frame (.zero _ _)
  have joinedHead : loadWord (getListJoin before) .ss ((getListJoin before).regs .sp)=encodePtr head := by
    simpa only [loadWord,getListJoin,setIp] using savedHead
  have joinedTail : (getListJoin before).regs .ax=encodePtr tail := by
    simpa only [getListJoin,setIp] using tailWord
  have joinedBx : (getListJoin before).regs .bx=2 := by simpa only [getListJoin,setIp] using bx
  have joinedCs : (getListJoin before).segments .cs=0x7c0 := by simpa only [getListJoin,setIp] using cs
  have joinedSs : (getListJoin before).segments .ss=0x7c0 := by simpa only [getListJoin,setIp] using ss
  have joinedLower : 512≤((getListJoin before).regs .sp).toNat := by
    simpa only [getListJoin,setIp] using lower
  have joinedUpper : ((getListJoin before).regs .sp).toNat+3<32768 := by
    simpa only [getListJoin,setIp] using upper
  obtain ⟨suffix,fullSteps,archSteps,suffixPost⟩ :=
    FirmwareAdmittedEvlisConsDraft.admitted_evlis_cons_seven_first_return
      (Protected := Protected) (semantic := semantic) (before := getListJoin before)
      (headValue := head) (tailValues := tail) world joinedRep joinedHead joinedTail headBound tailBound
      joinedCode joinedEntry room joinedBx joinedCs joinedSs joinedLower joinedUpper
  have actual : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat+2<(st.regs .sp).toNat)
      8 before (getListCons before) world world [] := by
    simpa only [getListJoin,setIp,getListCons,List.nil_append] using actualPrefix.append_until suffix
  have original := get_list_cons_execution rep savedHead tailWord headBound tailBound code entry room bx cs ss
    lower upper world
  have models := admitted_until_actual_models actual
  exact ⟨actual,original.2.2.1,models.2,models.1,admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListConsCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListConsCurrentDraft.admitted_get_list_cons_eight_first_return



namespace SectorLisp.X86.FirmwareAdmittedGetListNilCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Actual371 XOR retains arbitrary AF, and373
RET reaches the natural original-SP first-return boundary. Original reader
representation and inclusive spare are inputs, not a supplied NIL result or
completed machine execution. Full reader post is calibrated after admission. -/
theorem admitted_get_list_nil_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {before : State} {world : BiosWorld} {limit : Nat}
    (rep : AssemblyReaderRep reader before world) (spare : ReaderSpareBytes before reader.finish limit)
    (code : RuntimeCodeLoaded before) (entry : before.ip=371)
    (upper : (before.regs .sp).toNat+1<32768) (auxiliary : Bool) (initial : Compatible before world) :
    AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      2 before (getListNilReturn auxiliary before) world world [] ∧
    ReaderProcedurePost reader reader before (getListNilReturn auxiliary before) world (.atom 0) ∧
    ReaderSpareBytes (getListNilReturn auxiliary before) reader.finish limit ∧
    ArchitectureCore.Steps 2 before (getListNilReturn auxiliary before) ∧
    BiosExecution 2 before (getListNilReturn auxiliary before) world world [] ∧
    Compatible (getListNilReturn auxiliary before) world := by
  have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary before) := code
  have nextEntry : (getListNilValue auxiliary before).ip=373 := by
    change before.ip+2=373
    rw [entry]
    rfl
  have nextStack : (getListNilValue auxiliary before).regs .sp=before.regs .sp := rfl
  have first : RuntimeCore.Step before (getListNilValue auxiliary before) :=
    ⟨auxiliary,get_list_site_step code .nilValue entry auxiliary⟩
  have second : RuntimeCore.Step (getListNilValue auxiliary before) (getListNilReturn auxiliary before) :=
    ⟨false,get_list_site_step nextCode .nilReturn nextEntry false⟩
  have firstFrame : OutsideInterpreterWriteFrame before (getListNilValue auxiliary before) := by
    intro point outside
    rfl
  have secondFrame : OutsideInterpreterWriteFrame (getListNilValue auxiliary before) (getListNilReturn auxiliary before) := by
    intro point outside
    rfl
  have raw := get_list_nil_return_execution rep.evaluation code entry world auxiliary
  have returnedStack : ((getListNilReturn auxiliary before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [raw.2.2.frame.stack,BitVec.toNat_add]
    rw [show (2 : Word).toNat=2 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have actual : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      2 before (getListNilReturn auxiliary before) world world [] :=
    .cpu (by omega) first firstFrame
      (.cpu (by rw [nextStack]; omega) second secondFrame (.done (by rw [returnedStack]; omega)))
  have calibrated := get_list_nil_reader_spare_return rep spare code entry auxiliary
  exact ⟨actual,calibrated.2.2.1,calibrated.2.2.2,calibrated.1,calibrated.2.1,
    admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListNilCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListNilCurrentDraft.admitted_get_list_nil_first_return



namespace SectorLisp.X86.FirmwareAdmittedInternSaveDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. Actual PUSH CX189 stores the existing scratch pointer and
enters190. The full original save post is derived from original RAM bounds;
no ordered-search result or successful Intern execution is a premise. -/
theorem admitted_intern_save_one_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scan : SymbolScanRep before 0 records finish)
    (scratchStart : (before.regs .cx).toNat=scratch) (scratchFinish : (before.regs .di).toNat=scratch+token.length)
    (code : RuntimeCodeLoaded before) (entry : before.ip=189)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(before.regs .sp).toNat-2 ∨ (before.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(before.regs .sp).toNat-2)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (internSave before) world world [] ∧
    InternSavePost semantic before (internSave before) scratch token records finish ∧
    ((internSave before).regs .sp).toNat=(before.regs .sp).toNat-2 ∧ Compatible (internSave before) world := by
  have step : RuntimeCore.Step before (internSave before) :=
    ⟨false,intern_site_step code .save entry false⟩
  have frame : OutsideInterpreterWriteFrame before (internSave before) := by
    intro point outside
    apply intern_save_byte_frame ss lower upper
    rcases outside with below | above
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (internSave before) world world [] := .cpu active step frame (.zero _ _)
  have full := intern_save_represented_execution rep tokenRep scan scratchStart scratchFinish code entry
    cs ss lower upper fields tokenSeparate tableSeparate world
  have stack : ((internSave before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [(intern_save_registers before).1]
    change (before.regs .sp-BitVec.ofNat 16 2).toNat=(before.regs .sp).toNat-2
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  exact ⟨actualPrefix,full.2.2.1,stack,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternSaveDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternSaveDraft.admitted_intern_save_one_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternPreparationDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. MOV190/SUB192/INC194/XOR195 are actual four CPU edges.
The explicit auxiliary is the XOR's permitted choice, with no chosen match
or name-table result. Each adjacent RAM frame and SP guard is intrinsic. -/
theorem admitted_intern_preparation_four_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=190) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      4 before (internPreparation4 auxiliary before) world world [] ∧
    RuntimeCodeLoaded (internPreparation4 auxiliary before) ∧
    InternPreparationPost before (internPreparation4 auxiliary before) ∧
    Compatible (internPreparation4 auxiliary before) world := by
  have ip1 : (internPreparation1 before).ip=192 := by change before.ip+2=192; rw [entry]; rfl
  have ip2 : (internPreparation2 before).ip=194 := by change (internPreparation1 before).ip+2=194; rw [ip1]; rfl
  have ip3 : (internPreparation3 before).ip=195 := by change (internPreparation2 before).ip+1=195; rw [ip2]; rfl
  have code1 : RuntimeCodeLoaded (internPreparation1 before) := code
  have code2 : RuntimeCodeLoaded (internPreparation2 before) := code
  have code3 : RuntimeCodeLoaded (internPreparation3 before) := code
  have step1 : RuntimeCore.Step before (internPreparation1 before) :=
    ⟨false,intern_site_step code .lengthStart entry false⟩
  have step2 : RuntimeCore.Step (internPreparation1 before) (internPreparation2 before) :=
    ⟨false,intern_site_step code1 .subtractStart ip1 false⟩
  have step3 : RuntimeCore.Step (internPreparation2 before) (internPreparation3 before) :=
    ⟨false,intern_site_step code2 .includeNul ip2 false⟩
  have step4 : RuntimeCore.Step (internPreparation3 before) (internPreparation4 auxiliary before) :=
    ⟨auxiliary,intern_site_step code3 .resetCandidate ip3 auxiliary⟩
  have frame1 : OutsideInterpreterWriteFrame before (internPreparation1 before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (internPreparation1 before) (internPreparation2 before) := by intro point outside; rfl
  have frame3 : OutsideInterpreterWriteFrame (internPreparation2 before) (internPreparation3 before) := by intro point outside; rfl
  have frame4 : OutsideInterpreterWriteFrame (internPreparation3 before) (internPreparation4 auxiliary before) := by intro point outside; rfl
  have sp1 : (internPreparation1 before).regs .sp=before.regs .sp := rfl
  have sp2 : (internPreparation2 before).regs .sp=before.regs .sp := rfl
  have sp3 : (internPreparation3 before).regs .sp=before.regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internPreparation1 before).regs .sp).toNat := by rw [sp1]; omega
  have active2 : ¬ceiling<((internPreparation2 before).regs .sp).toNat := by rw [sp2]; omega
  have active3 : ¬ceiling<((internPreparation3 before).regs .sp).toNat := by rw [sp3]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      4 before (internPreparation4 auxiliary before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.cpu active2 step3 frame3
      (.cpu active3 step4 frame4 (.zero _ _))))
  have post := intern_preparation_post entry auxiliary
  have finalCode : RuntimeCodeLoaded (internPreparation4 auxiliary before) := code
  exact ⟨actualPrefix,finalCode,post,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternPreparationDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternPreparationDraft.admitted_intern_preparation_four_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternReloadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

private theorem reload_stack_cancel (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bounded := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/- SOURCE_ONLY. POP197/PUSH198 re-store the actual word just read. All RAM
is restored, not merely protected outside the interpreter. The intermediate
SP+2 guard is retained and follows from the original READ parent ceiling. -/
theorem admitted_intern_reload_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=197)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (internCandidateReload2 before) world world [] ∧
    RuntimeCodeLoaded (internCandidateReload2 before) ∧
    InternCandidateReloadPost before (internCandidateReload2 before) ∧
    Compatible (internCandidateReload2 before) world := by
  have ip1 : (internCandidateReload1 before).ip=198 := by change before.ip+1=198; rw [entry]; rfl
  have code1 : RuntimeCodeLoaded (internCandidateReload1 before) := code
  have memory : (internCandidateReload2 before).memory=before.memory := by
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp+2-2))
      (loadWord before .ss (before.regs .sp))=before.memory
    rw [reload_stack_cancel]
    exact write16_read_back before.memory (physical (before.segments .ss) (before.regs .sp))
  have code2 : RuntimeCodeLoaded (internCandidateReload2 before) := by
    unfold RuntimeCodeLoaded
    rw [memory]
    exact code
  have step1 : RuntimeCore.Step before (internCandidateReload1 before) :=
    ⟨false,intern_site_step code .reload entry false⟩
  have step2 : RuntimeCore.Step (internCandidateReload1 before) (internCandidateReload2 before) :=
    ⟨false,intern_site_step code1 .resave ip1 false⟩
  have frame1 : OutsideInterpreterWriteFrame before (internCandidateReload1 before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (internCandidateReload1 before) (internCandidateReload2 before) := by
    intro point outside
    change (internCandidateReload2 before).memory point=before.memory point
    rw [memory]
  have popSp : ((internCandidateReload1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    change (before.regs .sp+2).toNat=(before.regs .sp).toNat+2
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internCandidateReload1 before).regs .sp).toNat := by rw [popSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (internCandidateReload2 before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.zero _ _))
  have runtime : RuntimeCore.Steps 2 before (internCandidateReload2 before) := .succ step1 (.succ step2 (.zero _))
  obtain ⟨out,steps,bios,outCode,outPost,all⟩ := intern_candidate_reload_execution code entry world
  have observed := all (internCandidateReload2 before) (ArchitectureCore.base_steps_lift runtime)
  exact ⟨actualPrefix,code2,observed.2.2,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternReloadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternReloadDraft.admitted_intern_reload_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternCandidateTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. MOV199/MOV201/CMP[DI],BH203/JE205 read actual RAM.
The full candidate post determines207 versus219; no selected match, NUL
location or search result is assumed. BH0 is an original preserved register. -/
theorem admitted_intern_candidate_four_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=199) (zero : readByteReg before .bh=0)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      4 before (internCandidateTail4 before) world world [] ∧
    RuntimeCodeLoaded (internCandidateTail4 before) ∧
    InternCandidateTailPost before (internCandidateTail4 before) ∧
    Compatible (internCandidateTail4 before) world := by
  have ip1 : (internCandidateTail1 before).ip=201 := by change before.ip+2=201; rw [entry]; rfl
  have ip2 : (internCandidateTail2 before).ip=203 := by change (internCandidateTail1 before).ip+2=203; rw [ip1]; rfl
  have ip3 : (internCandidateTail3 before).ip=205 := by change (internCandidateTail2 before).ip+2=205; rw [ip2]; rfl
  have code1 : RuntimeCodeLoaded (internCandidateTail1 before) := code
  have code2 : RuntimeCodeLoaded (internCandidateTail2 before) := code
  have code3 : RuntimeCodeLoaded (internCandidateTail3 before) := code
  have step1 : RuntimeCore.Step before (internCandidateTail1 before) := ⟨false,intern_site_step code .count entry false⟩
  have step2 : RuntimeCore.Step (internCandidateTail1 before) (internCandidateTail2 before) :=
    ⟨false,intern_site_step code1 .candidate ip1 false⟩
  have step3 : RuntimeCore.Step (internCandidateTail2 before) (internCandidateTail3 before) :=
    ⟨false,intern_site_step code2 .compareEmpty ip2 false⟩
  have step4 : RuntimeCore.Step (internCandidateTail3 before) (internCandidateTail4 before) :=
    ⟨false,intern_site_step code3 .emptyBranch ip3 false⟩
  have frame1 : OutsideInterpreterWriteFrame before (internCandidateTail1 before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (internCandidateTail1 before) (internCandidateTail2 before) := by intro point outside; rfl
  have frame3 : OutsideInterpreterWriteFrame (internCandidateTail2 before) (internCandidateTail3 before) := by intro point outside; rfl
  have frame4 : OutsideInterpreterWriteFrame (internCandidateTail3 before) (internCandidateTail4 before) := by
    intro point outside
    change (execute (.branch .equal (BitVec.ofNat 16 12)) 2 (internCandidateTail3 before)).memory point=_
    simp only [execute]
    split <;> rfl
  have sp1 : (internCandidateTail1 before).regs .sp=before.regs .sp := rfl
  have sp2 : (internCandidateTail2 before).regs .sp=before.regs .sp := rfl
  have sp3 : (internCandidateTail3 before).regs .sp=before.regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internCandidateTail1 before).regs .sp).toNat := by rw [sp1]; omega
  have active2 : ¬ceiling<((internCandidateTail2 before).regs .sp).toNat := by rw [sp2]; omega
  have active3 : ¬ceiling<((internCandidateTail3 before).regs .sp).toNat := by rw [sp3]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      4 before (internCandidateTail4 before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.cpu active2 step3 frame3
      (.cpu active3 step4 frame4 (.zero _ _))))
  have runtime : RuntimeCore.Steps 4 before (internCandidateTail4 before) :=
    .succ step1 (.succ step2 (.succ step3 (.succ step4 (.zero _))))
  obtain ⟨out,steps,bios,outPost,all⟩ := intern_candidate_tail_execution code entry zero world
  have post := (all (internCandidateTail4 before) (ArchitectureCore.base_steps_lift runtime)).2
  have finalCode : RuntimeCodeLoaded (internCandidateTail4 before) := by
    unfold RuntimeCodeLoaded
    rw [post.memory,post.segments]
    exact code
  exact ⟨actualPrefix,finalCode,post,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternCandidateTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidateTailDraft.admitted_intern_candidate_four_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternComparePrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

def compared (before : State) := FullCore.execute .repeCmpsb 2 before
def comparedBranch (before : State) := execute (.branch .equal (BitVec.ofNat 16 10)) 2 (compared before)

/-- Actual REPE207/JE209 retains the real comparison flags and either221 or211.
No matched bytes, desired branch or successful search is a premise. -/
theorem admitted_intern_compare_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=207)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (comparedBranch before) world world [] ∧
    RuntimeCodeLoaded (comparedBranch before) ∧
    (comparedBranch before).memory=before.memory ∧
    (comparedBranch before).segments=before.segments ∧
    (comparedBranch before).regs .sp=before.regs .sp ∧
    (comparedBranch before).ip=(if (compared before).flags.zero then 221 else 211) ∧
    Compatible (comparedBranch before) world := by
  have ip1 : (compared before).ip=209 := by change before.ip+2=209; rw [entry]; rfl
  have data := repeCmpsbLoop_frame (before.regs .cx).toNat before
  have memory1 : (compared before).memory=before.memory := data.1
  have segments1 : (compared before).segments=before.segments := data.2.1
  have sp1 : (compared before).regs .sp=before.regs .sp :=
    intern_repe_register_frame (before.regs .cx).toNat before .sp (by decide) (by decide) (by decide)
  have code1 : RuntimeCodeLoaded (compared before) := by
    unfold RuntimeCodeLoaded
    rw [memory1,segments1]
    exact code
  have branchFrame : (comparedBranch before).memory=(compared before).memory ∧
      (comparedBranch before).segments=(compared before).segments ∧
      (comparedBranch before).regs=(compared before).regs := by
    unfold comparedBranch
    simp only [execute]
    split <;> exact ⟨rfl,rfl,rfl⟩
  have target : (comparedBranch before).ip=(if (compared before).flags.zero then 221 else 211) := by
    cases flag : (compared before).flags.zero <;>
      simp [comparedBranch,execute,conditionHolds,setIp,flag,ip1]
  have step1 : RuntimeCore.Step before (compared before) :=
    ⟨false,intern_site_step code .compareName entry false⟩
  have step2 : RuntimeCore.Step (compared before) (comparedBranch before) :=
    ⟨false,intern_site_step code1 .matchBranch ip1 false⟩
  have frame1 : OutsideInterpreterWriteFrame before (compared before) := by
    intro point outside
    exact congrFun memory1 point
  have frame2 : OutsideInterpreterWriteFrame (compared before) (comparedBranch before) := by
    intro point outside
    exact congrFun branchFrame.1 point
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((compared before).regs .sp).toNat := by rw [sp1]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (comparedBranch before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.zero _ _))
  have memory2 := branchFrame.1.trans memory1
  have segments2 := branchFrame.2.1.trans segments1
  have finalCode : RuntimeCodeLoaded (comparedBranch before) := by
    unfold RuntimeCodeLoaded
    rw [memory2,segments2]
    exact code
  exact ⟨actualPrefix,finalCode,memory2,segments2,
    (congrFun branchFrame.2.2 .sp).trans sp1,target,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternComparePrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternComparePrefixDraft.admitted_intern_compare_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternMismatchPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/-- The false ZF stage is derived by the preceding byte mismatch; XOR AF stays arbitrary. -/
theorem admitted_intern_mismatch_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=209)
    (different : before.flags.zero=false) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (internMismatchPrep3 auxiliary before) world world [] ∧
    RuntimeCodeLoaded (internMismatchPrep3 auxiliary before) ∧
    InternMismatchPrepPost before (internMismatchPrep3 auxiliary before) ∧
    Compatible (internMismatchPrep3 auxiliary before) world := by
  have ip1 : (internMismatchPrep1 before).ip=211 := by
    simp [internMismatchPrep1,internMismatchSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,execute,conditionHolds,setIp,different,entry]
  have ip2 : (internMismatchPrep2 before).ip=212 := by
    change (internMismatchPrep1 before).ip+1=212
    rw [ip1]
    rfl
  have frame1 : (internMismatchPrep1 before).memory=before.memory ∧
      (internMismatchPrep1 before).segments=before.segments ∧
      (internMismatchPrep1 before).regs=before.regs := by
    unfold internMismatchPrep1 internMismatchSiteInstruction
    simp only [RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute]
    split <;> exact ⟨rfl,rfl,rfl⟩
  have code1 : RuntimeCodeLoaded (internMismatchPrep1 before) := by
    unfold RuntimeCodeLoaded
    rw [frame1.1,frame1.2.1]
    exact code
  have code2 : RuntimeCodeLoaded (internMismatchPrep2 before) := code1
  have step1 : RuntimeCore.Step before (internMismatchPrep1 before) :=
    ⟨false,intern_site_step code .matchBranch entry false⟩
  have step2 : RuntimeCore.Step (internMismatchPrep1 before) (internMismatchPrep2 before) :=
    ⟨false,intern_site_step code1 .decrement ip1 false⟩
  have step3 : RuntimeCore.Step (internMismatchPrep2 before) (internMismatchPrep3 auxiliary before) :=
    ⟨auxiliary,intern_site_step code2 .clear ip2 auxiliary⟩
  have outside1 : OutsideInterpreterWriteFrame before (internMismatchPrep1 before) := by
    intro point outside
    exact congrFun frame1.1 point
  have outside2 : OutsideInterpreterWriteFrame (internMismatchPrep1 before) (internMismatchPrep2 before) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (internMismatchPrep2 before) (internMismatchPrep3 auxiliary before) := by
    intro point outside
    rfl
  have sp1 : (internMismatchPrep1 before).regs .sp=before.regs .sp := congrFun frame1.2.2 .sp
  have sp2 : (internMismatchPrep2 before).regs .sp=before.regs .sp := sp1
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internMismatchPrep1 before).regs .sp).toNat := by rw [sp1]; omega
  have active2 : ¬ceiling<((internMismatchPrep2 before).regs .sp).toNat := by rw [sp2]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (internMismatchPrep3 auxiliary before) world world [] :=
    .cpu active0 step1 outside1 (.cpu active1 step2 outside2 (.cpu active2 step3 outside3 (.zero _ _)))
  have post := intern_mismatch_prep_post entry different auxiliary
  have finalCode : RuntimeCodeLoaded (internMismatchPrep3 auxiliary before) := by
    unfold RuntimeCodeLoaded
    rw [post.memory,post.segments]
    exact code
  exact ⟨actualPrefix,finalCode,post,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternMismatchPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternMismatchPrefixDraft.admitted_intern_mismatch_three_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternScanStepDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/-- Actual SCAS214/JNE215; the RAM byte selects214 or217 without a selected endpoint premise. -/
theorem admitted_intern_scan_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=214)
    (forward : before.flags.direction=false) (zero : readByteReg before .al=0)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (internScan2 before) world world [] ∧
    RuntimeCodeLoaded (internScan2 before) ∧
    InternScanStepPost before (internScan2 before) ∧
    Compatible (internScan2 before) world := by
  have ip1 : (internScan1 before).ip=215 := by
    change before.ip+BitVec.ofNat 16 1=215
    rw [entry]
    rfl
  have code1 : RuntimeCodeLoaded (internScan1 before) := code
  have step1 : RuntimeCore.Step before (internScan1 before) :=
    ⟨false,intern_site_step code .scan entry false⟩
  have step2 : RuntimeCore.Step (internScan1 before) (internScan2 before) :=
    ⟨false,intern_site_step code1 .scanBranch ip1 false⟩
  have frame1 : OutsideInterpreterWriteFrame before (internScan1 before) := by
    intro point outside
    rfl
  have frame2 : OutsideInterpreterWriteFrame (internScan1 before) (internScan2 before) := by
    intro point outside
    change (execute (.branch .notEqual (BitVec.ofNat 16 65533)) 2
      (internScan1 before)).memory point=_
    simp only [execute]
    split <;> rfl
  have sp1 : (internScan1 before).regs .sp=before.regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internScan1 before).regs .sp).toNat := by rw [sp1]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (internScan2 before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.zero _ _))
  have result := intern_scan_step_execution code entry forward zero world
  have finalCode : RuntimeCodeLoaded (internScan2 before) := by
    unfold RuntimeCodeLoaded
    rw [result.2.2.1.memory,result.2.2.1.segments]
    exact code
  exact ⟨actualPrefix,finalCode,result.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternScanStepDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternScanStepDraft.admitted_intern_scan_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternJumpPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/-- Real Runtime-only JMP217. This is not represented as a FullCore instruction. -/
theorem admitted_intern_jump_one_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=217)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (internCandidateJump before) world world [] ∧
    RuntimeCodeLoaded (internCandidateJump before) ∧ (internCandidateJump before).ip=197 ∧
    (internCandidateJump before).regs=before.regs ∧
    (internCandidateJump before).memory=before.memory ∧
    (internCandidateJump before).segments=before.segments ∧
    (internCandidateJump before).flags=before.flags ∧ Compatible (internCandidateJump before) world := by
  have step1 : RuntimeCore.Step before (internCandidateJump before) :=
    ⟨false,intern_site_step code .nextCandidate entry false⟩
  have frame1 : OutsideInterpreterWriteFrame before (internCandidateJump before) := by
    intro point outside
    rfl
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (internCandidateJump before) world world [] := .cpu active step1 frame1 (.zero _ _)
  have target : (internCandidateJump before).ip=197 := by
    change before.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65514=197
    rw [entry]
    rfl
  have loaded : RuntimeCodeLoaded (internCandidateJump before) := by
    intro i hi
    exact code i hi
  have registers : (internCandidateJump before).regs=before.regs := by
    simp only [internCandidateJump, RuntimeCore.execute, setIp]
  have memory : (internCandidateJump before).memory=before.memory := by
    simp only [internCandidateJump, RuntimeCore.execute, setIp]
  have segments : (internCandidateJump before).segments=before.segments := by
    simp only [internCandidateJump, RuntimeCore.execute, setIp]
  have flags : (internCandidateJump before).flags=before.flags := by
    simp only [internCandidateJump, RuntimeCore.execute, setIp]
  exact ⟨actualPrefix,loaded,target,registers,memory,segments,flags,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternJumpPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternJumpPrefixDraft.admitted_intern_jump_one_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternCopyReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. REP219 uses the sealed per-iteration boot-segment write
frame. POP221/RET222 are readonly. Actual saved pointer and caller are read
from original RAM; no copy result, future-empty byte or successful Intern is
assumed here. Full table/heap update needs separate original resources. -/
theorem admitted_intern_copy_return_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {scratch finish length ceiling : Nat}
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 finish)
    (count : before.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : before.flags.direction=false) (ds : before.segments .ds=0x7c0)
    (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0) (cs : before.segments .cs=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768)
    (codeSeparate : 471≤finish) (stackSeparate : finish+length+1≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+3<32768) (code : RuntimeCodeLoaded before) (entry : before.ip=219)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (internCopyReturn before) world world [] ∧
    RuntimeCodeLoaded (internCopyReturn before) ∧ InternCopyReturnPost before (internCopyReturn before) ∧
    ((internCopyReturn before).regs .sp).toNat=(before.regs .sp).toNat+4 ∧
    Compatible (internCopyReturn before) world := by
  have data := intern_copy_data_frame before
  have copySp : (internCopy before).regs .sp=before.regs .sp := data.1 .sp (by decide) (by decide) (by decide)
  have popSp : (internRestoreFrontier before).regs .sp=before.regs .sp+2 := by
    change (internCopy before).regs .sp+2=before.regs .sp+2
    rw [copySp]
  have copyCode := intern_copy_runtime_loaded code cs source destination count forward ds es sourceEnd destinationEnd codeSeparate
  have popCode : RuntimeCodeLoaded (internRestoreFrontier before) := copyCode
  have copyIp : (internCopy before).ip=221 := by
    rw [internCopy,execute_repMovsb]
    change before.ip+2=221
    rw [entry]
    rfl
  have popIp : (internRestoreFrontier before).ip=222 := by change (internCopy before).ip+1=222; rw [copyIp]; rfl
  have step1 : RuntimeCore.Step before (internCopy before) := ⟨false,intern_site_step code .copyName entry false⟩
  have step2 : RuntimeCore.Step (internCopy before) (internRestoreFrontier before) := ⟨false,intern_site_step copyCode .restore copyIp false⟩
  have step3 : RuntimeCore.Step (internRestoreFrontier before) (internCopyReturn before) := ⟨false,intern_site_step popCode .returnCaller popIp false⟩
  have frame1 : OutsideInterpreterWriteFrame before (internCopy before) :=
    FirmwareCpuWriteFrameDraft.rep_movsb_execute_outside before 2 es
  have frame2 : OutsideInterpreterWriteFrame (internCopy before) (internRestoreFrontier before) := by intro point outside; rfl
  have frame3 : OutsideInterpreterWriteFrame (internRestoreFrontier before) (internCopyReturn before) := by intro point outside; rfl
  have popNat : ((internRestoreFrontier before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [popSp,BitVec.toNat_add]
    rw [show (2 : Word).toNat=2 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((internCopy before).regs .sp).toNat := by rw [copySp]; omega
  have active2 : ¬ceiling<((internRestoreFrontier before).regs .sp).toNat := by rw [popNat]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (internCopyReturn before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.cpu active2 step3 frame3 (.zero _ _)))
  have full := intern_copy_return_execution source destination count forward ds es ss cs sourceEnd destinationEnd
    codeSeparate stackSeparate upper code entry world
  have stack : ((internCopyReturn before).regs .sp).toNat=(before.regs .sp).toNat+4 := by
    rw [full.2.2.2.1.stack,BitVec.toNat_add]
    rw [show (4 : Word).toNat=4 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,stack,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedInternCopyReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCopyReturnDraft.admitted_intern_copy_return_three_prefix



namespace SectorLisp.X86.FirmwareAdmittedInternReturnPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

def restored (before : State) := execute (.pop .cx) 1 before
def returned (before : State) := execute .ret 1 (restored before)

/-- POP221/RET222 consume the actual saved words. No chosen return IP is an input. -/
theorem admitted_intern_return_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=221)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (returned before) world world [] ∧ RuntimeCodeLoaded (returned before) ∧
    (returned before).regs .cx=loadWord before .ss (before.regs .sp) ∧
    (returned before).ip=loadWord before .ss (before.regs .sp+2) ∧
    (returned before).regs .sp=before.regs .sp+4 ∧
    (∀ reg, reg≠.cx → reg≠.sp → (returned before).regs reg=before.regs reg) ∧
    (returned before).memory=before.memory ∧ (returned before).segments=before.segments ∧
    (returned before).flags=before.flags ∧
    ((returned before).regs .sp).toNat=(before.regs .sp).toNat+4 ∧
    Compatible (returned before) world := by
  have ip1 : (restored before).ip=222 := by change before.ip+1=222; rw [entry]; rfl
  have code1 : RuntimeCodeLoaded (restored before) := code
  have step1 : RuntimeCore.Step before (restored before) :=
    ⟨false,intern_site_step code .restore entry false⟩
  have step2 : RuntimeCore.Step (restored before) (returned before) :=
    ⟨false,intern_site_step code1 .returnCaller ip1 false⟩
  have frame1 : OutsideInterpreterWriteFrame before (restored before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (restored before) (returned before) := by intro point outside; rfl
  have popNat : ((restored before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    change (before.regs .sp+2).toNat=_
    rw [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((restored before).regs .sp).toNat := by rw [popNat]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (returned before) world world [] :=
    .cpu active0 step1 frame1 (.cpu active1 step2 frame2 (.zero _ _))
  have stack : (returned before).regs .sp=before.regs .sp+4 := by
    change (before.regs .sp+2)+2=before.regs .sp+4
    rw [BitVec.add_assoc]
    rfl
  have stackNat : ((returned before).regs .sp).toNat=(before.regs .sp).toNat+4 := by
    rw [stack,BitVec.toNat_add,show (4 : Word).toNat=4 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨actualPrefix,code,?_,?_,stack,?_,rfl,rfl,rfl,stackNat,actualPrefix.compatible transport initial⟩
  · rfl
  · rfl
  · intro reg notCx notSp
    simp [returned,restored,execute,setReg,setIp,notCx,notSp]

end SectorLisp.X86.FirmwareAdmittedInternReturnPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternReturnPrefixDraft.admitted_intern_return_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedReadDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY. Actual CMP185/JE187 are constructed directly from their
closed byte certificates. Neither ZF nor a desired189/288 endpoint is assumed. -/
theorem admitted_read_dispatch_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getObjectDispatch before) world world [] ∧
    RuntimeCodeLoaded (getObjectDispatch before) ∧
    GetObjectDispatchPost before (getObjectDispatch before) ∧ Compatible (getObjectDispatch before) world := by
  have compareIp : (getObjectCompare before).ip=187 := by change before.ip+2=187; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (getObjectCompare before) := code
  have first : FullCore.step before=some (getObjectCompare before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))
      (length := 2) code 185 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (getObjectCompare before)=some (getObjectDispatch before) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 99)))
      (length := 2) compareCode 187 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have frame1 : OutsideInterpreterWriteFrame before (getObjectCompare before) := by
    intro point outside
    rfl
  have frame2 : OutsideInterpreterWriteFrame (getObjectCompare before) (getObjectDispatch before) := by
    intro point outside
    change (execute (.branch .equal (BitVec.ofNat 16 99)) 2 (getObjectCompare before)).memory point=_
    simp only [execute]
    split <;> rfl
  have compareSp : (getObjectCompare before).regs .sp=before.regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((getObjectCompare before).regs .sp).toNat := by rw [compareSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getObjectDispatch before) world world [] :=
    .cpu active0 ⟨false,ArchitectureCore.full_step_all_choices first false⟩ frame1
      (.cpu active1 ⟨false,ArchitectureCore.full_step_all_choices second false⟩ frame2 (.zero _ _))
  have full := get_object_dispatch_execution code entry world
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedReadDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadDispatchDraft.admitted_read_dispatch_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenEchoCallDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Actual102 CALL44 targets149 and saves105.
The cache word is the real keyboard-return AX, not a chosen token result. -/
theorem admitted_token_echo_call_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {heap : Heap} {next ceiling : Nat} {world : BiosWorld}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getTokenEchoCall before) world world [] ∧
    MachineHeap (getTokenEchoCall before) heap next ∧ RuntimeCodeLoaded (getTokenEchoCall before) ∧
    (getTokenEchoCall before).ip=149 ∧ loadWord (getTokenEchoCall before) .ss ((getTokenEchoCall before).regs .sp)=105 ∧
    (getTokenEchoCall before).regs .bp=before.regs .ax ∧
    ((getTokenEchoCall before).regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    InterruptLayout (getTokenEchoCall before) ∧ Compatible (getTokenEchoCall before) world := by
  have cacheCode : RuntimeCodeLoaded (getTokenCache before) := code
  have cacheIp : (getTokenCache before).ip=102 := by change before.ip+2=102; rw [entry]; rfl
  have cacheSp : (getTokenCache before).regs .sp=before.regs .sp := rfl
  have first : RuntimeCore.Step before (getTokenCache before) :=
    ⟨false,get_token_site_step code .cache entry false⟩
  have second : RuntimeCore.Step (getTokenCache before) (getTokenEchoCall before) :=
    ⟨false,get_token_site_step cacheCode .echo cacheIp false⟩
  have frame1 : OutsideInterpreterWriteFrame before (getTokenCache before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (getTokenCache before) (getTokenEchoCall before) := by
    intro point outside
    change (getTokenEchoCall before).memory point=before.memory point
    apply get_token_echo_byte_frame entry ss (by omega) upper
    rcases outside with below | above
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((getTokenCache before).regs .sp).toNat := by rw [cacheSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getTokenEchoCall before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.zero _ _))
  have full := get_token_echo_prelude_execution rep code entry cs ss (by omega) upper world
  have registers := get_token_echo_registers before
  have stack : ((getTokenEchoCall before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    have encoded : (2 : Word)=BitVec.ofNat 16 2 := by decide
    rw [registers.1,encoded]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall before) :=
    ⟨(congrFun registers.2.2.2.1 .ss).trans ss,by rw [stack]; omega,by rw [stack]; omega⟩
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,full.2.2.2.2.1,
    get_token_echo_return_word entry,registers.2.1,stack,layout,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenEchoCallDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoCallDraft.admitted_token_echo_call_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenDecisionStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. The lookahead CMP is three bytes but one CPU
edge. Each real CMP/jump pair retains the original SP/readonly frames. -/
theorem admitted_token_decision_stage_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (stage : TokenDecisionStage) {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (tokenStageJump stage before) world world [] ∧
    RuntimeCodeLoaded (tokenStageJump stage before) ∧
    TokenDecisionStagePost stage before (tokenStageJump stage before) ∧
    Compatible (tokenStageJump stage before) world := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage before) := by cases stage <;> exact code
  have compareIp : (tokenStageCompare stage before).ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change before.ip+_= _ <;> rw [entry] <;> rfl
  have compareFixed : RuntimeCore.execute false (getTokenSiteInstruction (tokenStageCompareSite stage))
      (getTokenSiteLength (tokenStageCompareSite stage)) before=tokenStageCompare stage before := rfl
  have branchFixed : RuntimeCore.execute false (getTokenSiteInstruction (tokenStageBranchSite stage))
      (getTokenSiteLength (tokenStageBranchSite stage)) (tokenStageCompare stage before)=tokenStageJump stage before := by
    cases stage <;> rfl
  have first : RuntimeCore.Step before (tokenStageCompare stage before) :=
    ⟨false,by simpa only [compareFixed] using get_token_site_step code (tokenStageCompareSite stage) entry false⟩
  have second : RuntimeCore.Step (tokenStageCompare stage before) (tokenStageJump stage before) :=
    ⟨false,by simpa only [branchFixed] using get_token_site_step compareCode (tokenStageBranchSite stage) compareIp false⟩
  have frame1 : OutsideInterpreterWriteFrame before (tokenStageCompare stage before) := by
    intro point outside
    cases stage <;> rfl
  have frame2 : OutsideInterpreterWriteFrame (tokenStageCompare stage before) (tokenStageJump stage before) := by
    intro point outside
    change (execute (.branch (tokenStageCondition stage) (tokenStageDisplacement stage)) 2
      (tokenStageCompare stage before)).memory point=_
    simp only [execute]
    split <;> rfl
  have compareSp : (tokenStageCompare stage before).regs .sp=before.regs .sp := by cases stage <;> rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((tokenStageCompare stage before).regs .sp).toNat := by rw [compareSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (tokenStageJump stage before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.zero _ _))
  have full := token_stage_execution stage code entry world
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenDecisionStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenDecisionStageDraft.admitted_token_decision_stage_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenCpuPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Each CPU edge has its own intrinsic memory
frame and original SP guard; no successful scanner or service is assumed. -/
theorem admitted_token_enter_one_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getTokenEnter before) world world [] ∧
    GetTokenEnterPost before (getTokenEnter before) ∧
    RuntimeCodeLoaded (getTokenEnter before) ∧ Compatible (getTokenEnter before) world := by
  have full := get_token_enter_execution code entry world
  have runtime : RuntimeCore.Step before (getTokenEnter before) :=
    ⟨false,get_token_site_step code .enter entry false⟩
  have frame : OutsideInterpreterWriteFrame before (getTokenEnter before) := by
    intro point outside
    rfl
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getTokenEnter before) world world [] := .cpu active runtime frame (.zero _ _)
  exact ⟨actualPrefix,full.2.2.2.1,full.2.2.1,actualPrefix.compatible transport initial⟩

theorem admitted_token_repeat_dispatch_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=88)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (getTokenLoopSkip before) world world [] ∧
    GetTokenLoopDispatchPost before (getTokenLoopSkip before) ∧
    RuntimeCodeLoaded (getTokenLoopSkip before) ∧ Compatible (getTokenLoopSkip before) world := by
  have lookIp : (getTokenLoopLook before).ip=90 := by change before.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by
    change (getTokenLoopLook before).ip+2=92
    rw [lookIp]
    rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  have lookSp : (getTokenLoopLook before).regs .sp=before.regs .sp :=
    writeByteReg_other_word before .al (readByteReg before .dl) .sp (by decide)
  have compareSp : (getTokenLoopSpace before).regs .sp=(getTokenLoopLook before).regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((getTokenLoopLook before).regs .sp).toNat := by rw [lookSp]; omega
  have active2 : ¬ceiling<((getTokenLoopSpace before).regs .sp).toNat := by
    rw [compareSp,lookSp]
    omega
  have first : RuntimeCore.Step before (getTokenLoopLook before) :=
    ⟨false,get_token_site_step code .look entry false⟩
  have second : RuntimeCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    ⟨false,get_token_site_step lookCode .space lookIp false⟩
  have third : RuntimeCore.Step (getTokenLoopSpace before) (getTokenLoopSkip before) :=
    ⟨false,get_token_site_step compareCode .skip compareIp false⟩
  have frame1 : OutsideInterpreterWriteFrame before (getTokenLoopLook before) := by intro point outside; rfl
  have frame2 : OutsideInterpreterWriteFrame (getTokenLoopLook before) (getTokenLoopSpace before) := by
    intro point outside
    rfl
  have frame3 : OutsideInterpreterWriteFrame (getTokenLoopSpace before) (getTokenLoopSkip before) := by
    intro point outside
    change (execute (.branch .belowOrEqual (BitVec.ofNat 16 2)) 2 (getTokenLoopSpace before)).memory point=_
    simp only [execute]
    split <;> rfl
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (getTokenLoopSkip before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.cpu active2 third frame3 (.zero _ _)))
  have full := get_token_loop_dispatch_execution code entry world
  exact ⟨actualPrefix,full.2.2.2.1,full.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenCpuPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenCpuPrefixDraft.admitted_token_enter_one_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedTokenCpuPrefixDraft.admitted_token_repeat_dispatch_three_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenStorePrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. STOSB writes the actual AL at ES:DI; the
XOR auxiliary choice is explicit. Only the existing executable-byte separation
is required to transport the code into the next actual instruction. -/
theorem admitted_token_store_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=94)
    (forward : before.flags.direction=false) (cs : before.segments .cs=0x7c0)
    (es : before.segments .es=0x7c0) (codeSeparate : 471≤(before.regs .di).toNat)
    (auxiliary : Bool) (bounded : (before.regs .sp).toNat≤ceiling)
    (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (getTokenStoredKeyboard auxiliary before) world world [] ∧
    GetTokenStoredKeyboardPost before (getTokenStoredKeyboard auxiliary before) ∧
    RuntimeCodeLoaded (getTokenStoredKeyboard auxiliary before) ∧
    (getTokenStoredKeyboard auxiliary before).regs .sp=before.regs .sp ∧
    Compatible (getTokenStoredKeyboard auxiliary before) world := by
  have stored := get_token_store_execution code entry forward world
  have storedPost := stored.2.2.1
  have storedCode := get_token_store_code code cs es codeSeparate
  have exchangedCode : RuntimeCodeLoaded (getTokenExchange before) := storedCode
  have exchangeIp : (getTokenExchange before).ip=96 := by
    change (getTokenStore before).ip+1=96
    rw [storedPost.entry]
    rfl
  have storedSp : (getTokenStore before).regs .sp=before.regs .sp := storedPost.registers .sp (by decide)
  have exchangedSp : (getTokenExchange before).regs .sp=(getTokenStore before).regs .sp := rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((getTokenStore before).regs .sp).toNat := by rw [storedSp]; omega
  have active2 : ¬ceiling<((getTokenExchange before).regs .sp).toNat := by
    rw [exchangedSp,storedSp]
    omega
  have first : RuntimeCore.Step before (getTokenStore before) :=
    ⟨false,get_token_site_step code .store entry false⟩
  have second : RuntimeCore.Step (getTokenStore before) (getTokenExchange before) :=
    ⟨false,get_token_site_step storedCode .exchange storedPost.entry false⟩
  have third : RuntimeCore.Step (getTokenExchange before) (getTokenStoredKeyboard auxiliary before) :=
    ⟨auxiliary,get_token_site_step exchangedCode .zero exchangeIp auxiliary⟩
  have frame1 : OutsideInterpreterWriteFrame before (getTokenStore before) :=
    FirmwareCpuWriteFrameDraft.stosb_execute_outside before 1 es
  have frame2 : OutsideInterpreterWriteFrame (getTokenStore before) (getTokenExchange before) := by
    intro point outside
    rfl
  have frame3 : OutsideInterpreterWriteFrame (getTokenExchange before) (getTokenStoredKeyboard auxiliary before) := by
    intro point outside
    rfl
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 before (getTokenStoredKeyboard auxiliary before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.cpu active2 third frame3 (.zero _ _)))
  have full := get_token_store_tail_execution code entry forward cs es codeSeparate auxiliary world
  have post := full.2.2.2.1
  exact ⟨actualPrefix,post,full.2.2.1,post.registers .sp (by decide) (by decide) (by decide),
    actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenStorePrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenStorePrefixDraft.admitted_token_store_three_prefix



namespace SectorLisp.X86.FirmwareAdmittedEmptyCpuPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/-- Forward projection of an already constructed empty-event SAME prefix.
An admitted service contributes an event, so it cannot occur in this prefix. -/
theorem admitted_empty_prefix_runtime {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosPrefix Protected halt count before out world after events)
    (empty : events=[]) : RuntimeCore.Steps count before out := by
  revert empty
  induction run with
  | zero => intro empty; exact .zero _
  | cpu active step frame tail ih =>
    intro empty
    exact .succ step (ih empty)
  | service active call tail ih =>
    intro empty
    cases empty

end SectorLisp.X86.FirmwareAdmittedEmptyCpuPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedEmptyCpuPrefixDraft.admitted_empty_prefix_runtime



namespace SectorLisp.X86.FirmwareAdmittedReadCallerDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. The actual CALL targets86 and saves185.
No scanner result, BIOS witness or successful reader execution is assumed. -/
theorem read_token_call_outside {before : State} (entry : before.ip=182)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (getObjectTokenCall before) := by
  intro point outside
  apply get_object_token_call_byte_frame entry ss lower upper
  rcases outside with below | above
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem admitted_read_token_call_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish ceiling : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10)
    (zero : readByteReg before .bh=0)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getObjectTokenCall before) world world [] ∧
    GetObjectTokenEntryPost semantic before (getObjectTokenCall before) records finish world ∧
    RuntimeCore.Step before (getObjectTokenCall before) ∧
    OutsideInterpreterWriteFrame before (getObjectTokenCall before) ∧
    Compatible (getObjectTokenCall before) world := by
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss
    lower upper fields tableSeparate zero world
  have runtime : RuntimeCore.Step before (getObjectTokenCall before) :=
    ⟨false,get_object_token_call_step code entry false⟩
  have frame := read_token_call_outside entry ss (by omega) upper
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getObjectTokenCall before) world world [] :=
    .cpu active runtime frame (.zero _ _)
  exact ⟨actualPrefix,prepared,runtime,frame,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedReadCallerDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadCallerDraft.read_token_call_outside
#print axioms SectorLisp.X86.FirmwareAdmittedReadCallerDraft.admitted_read_token_call_prefix


namespace SectorLisp.X86.FirmwareAdmittedReaderMotivesDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY. Strengthen the three original ReaderMachineRealization
motives with an actually constructed SAME natural-first-return and final Compatible.
Every original resource/name/spare/entry/state/world/event index is retained.
These predicates are induction targets, never firmware availability assumptions. -/
def AdmittedReaderMachineExecution (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (input output : AssemblyReader.ReaderState) (before : State) (world : BiosWorld)
    (value : Ptr) (events : List BiosEvent) (limit : Nat) : Prop :=
  ∃ count out after,
    AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      count before out world after events ∧
    ReaderProcedurePost input output before out after value ∧ ReaderSpareBytes out output.finish limit ∧
    Compatible out after

def AdmittedReadMachineRealizes (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (input output : AssemblyReader.ReaderState) (value : Ptr) (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderMachineEntry input st world 182 → Compatible st world →
    AdmittedReaderMachineExecution Compatible Protected input output st world value events limit

def AdmittedObjectMachineRealizes (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (token : List Byte) (input output : AssemblyReader.ReaderState)
    (value : Ptr) (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderObjectMachineEntry input st world token → Compatible st world →
    AdmittedReaderMachineExecution Compatible Protected input output st world value events limit

def AdmittedListMachineRealizes (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop)
    (input output : AssemblyReader.ReaderState) (value : Ptr) (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderMachineEntry input st world 288 → Compatible st world →
    AdmittedReaderMachineExecution Compatible Protected input output st world value events limit

theorem admitted_reader_execution_original
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    {value : Ptr} {events : List BiosEvent} {limit : Nat}
    (actual : AdmittedReaderMachineExecution Compatible Protected input output before world value events limit) :
    ReaderMachineExecution input output before world value events limit := by
  obtain ⟨count,out,after,run,post,spare,compatible⟩ := actual
  have models := admitted_until_actual_models run
  exact ⟨count,out,after,models.2,models.1,post,spare⟩

end SectorLisp.X86.FirmwareAdmittedReaderMotivesDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMotivesDraft.admitted_reader_execution_original



namespace SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft

open AssemblyPrinter

/- SOURCE_ONLY / UNCOMPILED. This calibrates the SAME actual character post
produced by the admitted constructor. No raw firmware environment, successful
reader or extra spare-byte premise is supplied. -/
end SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft.token_echo_lower_frame_of_actual_character_post



namespace SectorLisp.X86.FirmwareAdmittedTokenReturnLowerPostDraft

/- SOURCE_ONLY / UNCOMPILED. The true sole118 memory store is in high
scratch RAM. XCHG120 and RET121 are readonly. Uses actual output expression,
not a supplied successful trace, speculative zero memory or desired endpoint. -/
theorem token_return_original_low_frame {semantic : AssemblyLisp.EvalState}
    {before : State} {scratch finish allowance : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    {point : Address} (protection : TokenLowerProtected before point) :
    (getTokenReturn before).memory point=before.memory point := by
  have target : (physical (before.segments .ds) (before.regs .di)).toNat=
      31744+(before.regs .di).toNat := by
    rw [ready.representation.heap.ds,physical_boot_toNat]
  have apart : point≠physical (before.segments .ds) (before.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [target] at numeric
    have high := ready.heapSeparate
    have upper := ready.upper
    have below := protection.2.2
    omega
  have readonly : (getTokenReturn before).memory=(getTokenTerminate before).memory := rfl
  rw [readonly]
  exact get_token_terminate_byte_frame apart

end SectorLisp.X86.FirmwareAdmittedTokenReturnLowerPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenReturnLowerPostDraft.token_return_original_low_frame



namespace SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft

/- SOURCE_ONLY. This is pure post composition. Constructive consumers supply
all three posts from their actual independently available service/CPU paths. -/
end SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft.token_iteration_post_of_actual_parts


namespace SectorLisp.X86.FirmwareAdmittedGetListTokenReadyCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListCallerCurrentDraft FirmwareAdmittedTokenCpuPrefixDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts are READcaller57, TokenCpu81,
GetTokenEntryResources and AdmittedPrefixAppendKernelCheck. Ready at88 is a
conclusion of the real CALL and MOV; it is never an assumed scanner result. -/
theorem admitted_get_list_caller_token_ready_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish allowance ceiling : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (room : 32768+4*semantic.data.next+allowance+1<65536)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getTokenEnter (getListTokenCall before)) world world [] ∧
    TokenLoopReady semantic (getTokenEnter (getListTokenCall before))
      (32768+4*semantic.data.next) [] records finish allowance ∧
    (getTokenEnter (getListTokenCall before)).ip=88 ∧
    ((getTokenEnter (getListTokenCall before)).regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    Compatible (getTokenEnter (getListTokenCall before)) world := by
  obtain ⟨callPrefix,prepared,callStep,callFrame,callCompatible⟩ :=
    admitted_get_list_token_call_prefix transport rep scan code entry forward cs es ss lower upper
      fields tableSeparate zero bounded initial
  have calledBound : ((getListTokenCall before).regs .sp).toNat≤ceiling := by
    rw [prepared.stackNat]
    omega
  obtain ⟨enterPrefix,entered,enterCode,enterCompatible⟩ :=
    admitted_token_enter_one_prefix transport prepared.code prepared.entry calledBound callCompatible
  have ready := get_token_enter_ready prepared.representation prepared.symbols prepared.code entered room
    prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate
  have stack : ((getTokenEnter (getListTokenCall before)).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [entered.registers .sp (by decide),prepared.stackNat]
  exact ⟨by simpa only [List.nil_append] using callPrefix.append_prefix enterPrefix,
    ready,entered.entry,stack,enterCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListTokenReadyCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTokenReadyCurrentDraft.admitted_get_list_caller_token_ready_two_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListWholeHeadCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListHeadCallerCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Original whole cons resource derivation remains
unchanged. Only the actual admitted CALL295 prefix and its compatibility are
added; no head success or completed recursive run becomes an input. -/
theorem admitted_get_list_whole_head_entry {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    {token : List Byte} {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {ceiling : Nat} (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world)
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before input.finish limit)
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before (32768+4*input.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*input.eval.data.next+token.length)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (getListObjectCall before) world world [] ∧
    Compatible (getListObjectCall before) world ∧ GetListObjectEntryPost input.eval before (getListObjectCall before) (32768+4*input.eval.data.next)
      token input.records input.finish world ∧ AssemblyReaderRep input (getListObjectCall before) world ∧
      AssemblyReader.ReaderWholeResources input headState ((getListObjectCall before).regs .sp).toNat headBudget limit ∧
      ReaderSpareBytes (getListObjectCall before) input.finish limit ∧
      (readByteReg (getListObjectCall before) .al=40 ↔ token=[40]) ∧
      ((getListObjectCall before).regs .di).toNat=32768+4*input.eval.data.next+token.length := by
  have children := AssemblyReader.reader_whole_resources_list_children headCertificate tailCertificate whole
  have headNames := AssemblyReader.read_object_name_frame (AssemblyReader.object_stack_semantics headCertificate)
  have tailNames := AssemblyReader.read_list_name_frame (AssemblyReader.list_stack_semantics tailCertificate)
  have finalWithin : tailState.finish≤limit := whole.names.within
  have limitFloor := whole.names.limitFloor
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have lower : 514≤(before.regs .sp).toNat := by omega
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have tableSeparate : input.finish<(before.regs .sp).toNat-2 := by
    have initialWithin := Nat.le_trans headNames.1 tailNames.1
    omega
  have actual := get_list_object_reader_entry rep tokenRep code entry (by omega) cs ss lower
    whole.resources.stackUpper fields tableSeparate
  have childWhole : AssemblyReader.ReaderWholeResources input headState
      ((getListObjectCall before).regs .sp).toNat headBudget limit := by
    rw [actual.1.stackNat]
    exact children.1
  have childSpare := get_list_object_call_spare_bytes spare rep.evaluation.heap.ds cs ss lower
    whole.resources.stackUpper (by omega)
  have ax := actual.1.registers .ax (by decide)
  have al : readByteReg (getListObjectCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ax]
  have childDestination : ((getListObjectCall before).regs .di).toNat=32768+4*input.eval.data.next+token.length := by
    rw [actual.1.registers .di (by decide)]
    exact destination
  obtain ⟨actualPrefix,actualPost,actualStep,actualFrame,actualCompatible⟩ :=
    admitted_get_list_object_call_prefix transport rep.evaluation tokenRep rep.symbols (by omega) code entry cs ss
      lower whole.resources.stackUpper fields tableSeparate bounded initial
  exact ⟨actualPrefix,actualCompatible,actualPost,actual.2,childWhole,childSpare,
    by rw [al]; exact classification,childDestination⟩

end SectorLisp.X86.FirmwareAdmittedGetListWholeHeadCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListWholeHeadCurrentDraft.admitted_get_list_whole_head_entry



namespace SectorLisp.X86.FirmwareAdmittedGetListWholeTailCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListTailCallerCurrentDraft

/- NONIMPORT / SOURCE_ONLY. The proved head return is the exact recursive IH.
All original whole-resource/spare derivations remain. The real two CPU stores
and SAME prefix are derived, not an extra successful tail machine premise. -/
theorem admitted_get_list_whole_tail_entry {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState} {before called headReturn : State}
    {world headWorld : BiosWorld} {scratch : Nat} {token : List Byte} {head tail : Ptr}
    {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {ceiling : Nat} (bounded : (headReturn.regs .sp).toNat≤ceiling)
    (initial : Compatible headReturn headWorld)
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (pre : GetListObjectEntryPost input.eval before called scratch token input.records input.finish world)
    (headPost : ReaderProcedurePost input headState called headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (bx : before.regs .bx=2) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 headReturn (getListTailCall headReturn) headWorld headWorld [] ∧
    Compatible (getListTailCall headReturn) headWorld ∧ GetListTailEntryPost headState.eval headReturn (getListTailCall headReturn) head headState.records headState.finish headWorld ∧
      AssemblyReaderRep headState (getListTailCall headReturn) headWorld ∧
      AssemblyReader.ReaderWholeResources headState tailState ((getListTailCall headReturn).regs .sp).toNat tailBudget limit ∧
      ReaderSpareBytes (getListTailCall headReturn) headState.finish limit := by
  have children := AssemblyReader.reader_whole_resources_list_children headCertificate tailCertificate whole
  have headSemantic := AssemblyReader.object_stack_semantics headCertificate
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have tailNames := AssemblyReader.read_list_name_frame tailSemantic
  have tailLocal := AssemblyReader.list_stack_local tailCertificate
  change 16≤tailBudget at tailLocal
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have limitFloor := whole.names.limitFloor
  have finalWithin : tailState.finish≤limit := whole.names.within
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-14 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have headTable : headState.finish<(before.regs .sp).toNat-14 := by
    have monotone := tailNames.1
    omega
  have actual := get_list_head_tail_entry pre headSemantic headPost forward cs es ss (by omega)
    whole.resources.stackUpper fields headTable bx
  have bridge := get_list_head_return_bridge pre headPost
  have childWhole : AssemblyReader.ReaderWholeResources headState tailState
      ((getListTailCall headReturn).regs .sp).toNat tailBudget limit := by
    rw [actual.1.stackNat,bridge.stack]
    exact children.2
  have childSpare := get_list_tail_call_spare_bytes headSpare bridge.representation.evaluation.heap.ds
    ((congrFun bridge.segments .cs).trans cs) ((congrFun bridge.segments .ss).trans ss)
    (by rw [bridge.stack]; omega) (by rw [bridge.stack]; exact whole.resources.stackUpper)
    (by rw [bridge.stack]; omega)
  have heapFrame := AssemblyReader.read_object_heap_frame headSemantic
  have newFields : ∀ symbol car cdr, headState.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(headReturn.regs .sp).toNat-14 := by
    intro symbol car cdr defined
    rw [heapFrame.2.2] at defined
    rw [bridge.stack]
    exact fields symbol car cdr defined
  have zero : readByteReg headReturn .bh=0 := by
    change BitVec.ofNat 8 ((headReturn.regs .bx).toNat / 256)=0
    rw [bridge.bx,bx]
    decide
  obtain ⟨actualPrefix,actualPost,actualCompatible⟩ :=
    admitted_get_list_tail_call_two_prefix transport bridge.representation.evaluation bridge.representation.symbols
      bridge.code bridge.entry bridge.headWord bridge.headBound (bridge.direction.trans forward)
      ((congrFun bridge.segments .cs).trans cs) ((congrFun bridge.segments .es).trans es)
      ((congrFun bridge.segments .ss).trans ss) (by rw [bridge.stack]; omega)
      (by rw [bridge.stack]; exact whole.resources.stackUpper) newFields
      (by rw [bridge.stack]; exact headTable) zero bounded initial
  exact ⟨actualPrefix,actualCompatible,actualPost,actual.2,childWhole,childSpare⟩

end SectorLisp.X86.FirmwareAdmittedGetListWholeTailCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListWholeTailCurrentDraft.admitted_get_list_whole_tail_entry


namespace SectorLisp.X86.FirmwareAdmittedInternEntryPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternSaveDraft FirmwareAdmittedInternPreparationDraft

/- NONIMPORT: actual save52 r1614a + preparation58 r1615a + InternPreparationRep + PrefixAppend.
Typed memory and the BP cache update are pure consequences of actual save/preparation posts. -/
theorem admitted_intern_entry_five_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scan : SymbolScanRep before 0 records finish)
    (scratchStart : (before.regs .cx).toNat=scratch) (scratchFinish : (before.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded before) (entry : before.ip=189)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(before.regs .sp).toNat-2 ∨ (before.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(before.regs .sp).toNat-2) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      5 before (internPreparation4 auxiliary (internSave before)) world world [] ∧
    InternSavePost semantic before (internSave before) scratch token records finish ∧
    InternPreparedPost semantic (internSave before) (internPreparation4 auxiliary (internSave before)) scratch token records finish ∧
    RuntimeCodeLoaded (internPreparation4 auxiliary (internSave before)) ∧
    (internPreparation4 auxiliary (internSave before)).regs .sp=before.regs .sp-2 ∧
    ((internPreparation4 auxiliary (internSave before)).regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    Compatible (internPreparation4 auxiliary (internSave before)) world := by
  obtain ⟨savePrefix,saved,saveNat,saveCompatible⟩ := admitted_intern_save_one_prefix transport rep tokenRep scan
    scratchStart scratchFinish code entry cs ss lower upper fields tokenSeparate tableSeparate bounded initial
  have savedBound : ((internSave before).regs .sp).toNat≤ceiling := by rw [saveNat]; omega
  obtain ⟨prepPrefix,prepCode,prepPost,prepCompatible⟩ :=
    admitted_intern_preparation_four_prefix transport saved.code saved.entry auxiliary savedBound saveCompatible
  have prepared : InternPreparedPost semantic (internSave before)
      (internPreparation4 auxiliary (internSave before)) scratch token records finish := by
    refine ⟨prepPost,intern_preparation_eval_memory saved.representation prepPost,
      intern_preparation_token saved.tokenRep prepPost,intern_preparation_symbol_scan saved.scanRep prepPost,
      intern_preparation_count prepPost saved.scratchStart saved.scratchFinish countBound,?_⟩
    unfold loadWord
    rw [prepPost.memory,prepPost.segments]
  have stack : (internPreparation4 auxiliary (internSave before)).regs .sp=before.regs .sp-2 :=
    (prepPost.registers .sp (by decide) (by decide)).trans saved.stack
  have stackNat : ((internPreparation4 auxiliary (internSave before)).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [stack]
    change (before.regs .sp-BitVec.ofNat 16 2).toNat=(before.regs .sp).toNat-2
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      5 before (internPreparation4 auxiliary (internSave before)) world world [] := by
    simpa only [List.nil_append] using savePrefix.append_prefix prepPrefix
  exact ⟨actualPrefix,saved,prepared,prepCode,stack,stackNat,prepCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternEntryPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternEntryPrefixDraft.admitted_intern_entry_five_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternCandidatePrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternReloadDraft FirmwareAdmittedInternCandidateTailDraft

/- NONIMPORT / SOURCE_ONLY. Exact parents Reload66 + Candidate67.
Actual reloaded/resaved RAM and the actual first candidate byte determine
207 versus219. The intermediate POP's SP+2 guard is preserved. -/
theorem admitted_intern_candidate_six_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=197) (zero : readByteReg before .bh=0)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      6 before (internCandidateTail4 (internCandidateReload2 before)) world world [] ∧
    RuntimeCodeLoaded (internCandidateTail4 (internCandidateReload2 before)) ∧
    InternCandidatePreludePost before (internCandidateTail4 (internCandidateReload2 before)) ∧
    Compatible (internCandidateTail4 (internCandidateReload2 before)) world := by
  obtain ⟨front,reloadCode,reload,reloadCompatible⟩ :=
    admitted_intern_reload_two_prefix transport code entry upper bounded initial
  have restoredZero : readByteReg (internCandidateReload2 before) .bh=0 := by
    unfold readByteReg
    simp only [byteRegWord]
    rw [reload.registers .bx (by decide)]
    exact zero
  have restoredBound : ((internCandidateReload2 before).regs .sp).toNat≤ceiling := by rw [reload.stack]; omega
  obtain ⟨tailPrefix,tailCode,tail,tailCompatible⟩ :=
    admitted_intern_candidate_four_prefix transport reloadCode reload.entry restoredZero restoredBound reloadCompatible
  have post : InternCandidatePreludePost before (internCandidateTail4 (internCandidateReload2 before)) := by
    refine ⟨?_,(tail.registers .si (by decide) (by decide)).trans reload.source,?_,?_,
      (tail.registers .sp (by decide) (by decide)).trans reload.stack,?_,tail.memory.trans reload.memory,
      tail.segments.trans reload.segments,?_,?_,?_⟩
    · simpa [reload.memory,reload.segments,reload.registers .di (by decide)] using tail.entry
    · exact tail.counter.trans (reload.registers .bp (by decide))
    · exact tail.candidate.trans (reload.registers .di (by decide))
    · intro reg notSi notCx notAx
      exact (tail.registers reg notCx notAx).trans (reload.registers reg notSi)
    · exact tail.direction.trans (congrArg (fun flags => flags.direction) reload.flags)
    · exact tail.interrupt.trans (congrArg (fun flags => flags.interrupt) reload.flags)
    · exact tail.trap.trans (congrArg (fun flags => flags.trap) reload.flags)
  exact ⟨by simpa only [List.nil_append] using front.append_prefix tailPrefix,tailCode,post,tailCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternCandidatePrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidatePrefixDraft.admitted_intern_candidate_six_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternScanLoopDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternScanStepDraft

/- NONIMPORT. Exact parents: genuine scan2 r1623a + InternScanLoop + public Append29 r1437-root.
NulScanBytes is a pure represented-input certificate, not a machine result. -/
private theorem scan_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1) = (base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1) = BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i) = _
  rw [BitVec.add_assoc]

private theorem scan_bytes_tail {before next : State} {count : Nat}
    (bytes : NulScanBytes before (count+1)) (post : InternScanStepPost before next) :
    NulScanBytes next count := by
  constructor
  · intro i inside
    rw [post.memory,post.segments,post.destination,← scan_word_succ]
    exact bytes.body (i+1) (by omega)
  · rw [post.memory,post.segments,post.destination,← scan_word_succ]
    exact bytes.terminal

private theorem scan_loop_compose {before next out : State} {count : Nat}
    (first : InternScanStepPost before next) (tail : InternScanLoopPost next out count) :
    InternScanLoopPost before out (count+1) := by
  refine ⟨tail.entry,?_,tail.zero,?_,tail.memory.trans first.memory,
    tail.segments.trans first.segments,tail.direction.trans first.direction,
    tail.interrupt.trans first.interrupt,tail.trap.trans first.trap⟩
  · rw [tail.destination,first.destination,← scan_word_succ]
  · intro reg apart
    exact (tail.registers reg apart).trans (first.registers reg apart)

/-- Finite actual SCAS/JNE repetitions from the original represented first NUL. -/
theorem admitted_intern_nul_scan_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (count : Nat) (before : State) {world : BiosWorld} {ceiling : Nat}
    (bytes : NulScanBytes before count) (code : RuntimeCodeLoaded before)
    (entry : before.ip=214) (forward : before.flags.direction=false)
    (zero : readByteReg before .al=0) (bounded : (before.regs .sp).toNat≤ceiling)
    (initial : Compatible before world) :
    ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (2*(count+1)) before out world world [] ∧
      RuntimeCodeLoaded out ∧ InternScanLoopPost before out count ∧ Compatible out world := by
  induction count generalizing before with
  | zero =>
    have terminal : before.memory (physical (before.segments .es) (before.regs .di))=0 := by
      simpa using bytes.terminal
    obtain ⟨actualPrefix,finalCode,post,compatible⟩ :=
      admitted_intern_scan_two_prefix transport code entry forward zero bounded initial
    have finalPost : InternScanLoopPost before (internScan2 before) 0 := by
      refine ⟨?_,post.destination,post.zero.mpr terminal,post.registers,post.memory,
        post.segments,post.direction,post.interrupt,post.trap⟩
      simpa [terminal] using post.entry
    exact ⟨internScan2 before,actualPrefix,finalCode,finalPost,compatible⟩
  | succ count ih =>
    have nonzero : before.memory (physical (before.segments .es) (before.regs .di))≠0 := by
      simpa using bytes.body 0 (by omega)
    obtain ⟨first,firstCode,firstPost,firstCompatible⟩ :=
      admitted_intern_scan_two_prefix transport code entry forward zero bounded initial
    have nextEntry : (internScan2 before).ip=214 := by
      have target := firstPost.entry
      rw [if_neg nonzero] at target
      exact target
    have nextZero : readByteReg (internScan2 before) .al=0 := by
      unfold readByteReg
      simp only [byteRegWord]
      rw [firstPost.registers .ax (by decide)]
      exact zero
    have nextBound : ((internScan2 before).regs .sp).toNat≤ceiling := by
      rw [firstPost.registers .sp (by decide)]
      exact bounded
    obtain ⟨out,tail,finalCode,tailPost,compatible⟩ := ih (internScan2 before)
      (scan_bytes_tail bytes firstPost) firstCode nextEntry (firstPost.direction.trans forward)
      nextZero nextBound firstCompatible
    have cost : 2*(count+1+1)=2+2*(count+1) := by omega
    refine ⟨out,?_,finalCode,scan_loop_compose firstPost tailPost,compatible⟩
    rw [cost]
    simpa only [List.nil_append] using first.append_prefix tail

end SectorLisp.X86.FirmwareAdmittedInternScanLoopDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternScanLoopDraft.admitted_intern_nul_scan_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternNewNameCopyDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCopyReturnDraft FirmwareAdmittedEmptyCpuPrefixDraft

/- NONIMPORT: genuine REP/POP/RET72 r1620a + emptyCPU23 r1632a + original InternMissingReturn.
The full table/heap post is calibrated only after constructing actual SAME3.
The final empty byte is an original append resource derived from inclusive ReaderSpareBytes. -/
theorem admitted_intern_new_name_copy_three_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before current : State} {world : BiosWorld}
    {ceiling scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (missing : firstInitialName token records=none)
    (nonempty : token≠[]) (scratchWord : before.regs .cx=BitVec.ofNat 16 scratch)
    (copyEntry : InternMissingCopyEntryPost before current scratch finish token)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (es : before.segments .es=0x7c0)
    (forward : before.flags.direction=false)
    (sourceEnd : scratch+token.length+1<65536) (destinationEnd : finish+token.length+1<32768)
    (codeSeparate : 471≤finish) (tokenSeparate : finish+token.length+1≤scratch)
    (stackSeparate : finish+token.length+1≤(before.regs .sp).toNat)
    (stackBound : (before.regs .sp).toNat+3<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<finish)
    (empty : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible current world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      3 current (internCopyReturn current) world world [] ∧
    InternNewNamePost semantic before (internCopyReturn current) scratch finish token records ∧
    Compatible (internCopyReturn current) world := by
  have frame := copyEntry.frame
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  have ds : current.segments .ds=0x7c0 := (congrFun frame.segments .ds).trans rep.heap.ds
  have actualEs : current.segments .es=0x7c0 := (congrFun frame.segments .es).trans es
  have actualCs : current.segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have actualSs : current.segments .ss=0x7c0 := (congrFun frame.segments .ss).trans ss
  have actualForward : current.flags.direction=false := frame.direction.trans forward
  have actualBound : (current.regs .sp).toNat+2≤ceiling := by rw [stack]; exact bounded
  obtain ⟨actualPrefix,finalCode,actualPost,outNat,compatible⟩ :=
    admitted_intern_copy_return_three_prefix transport copyEntry.source copyEntry.destination copyEntry.counter
      actualForward ds actualEs actualSs actualCs sourceEnd destinationEnd codeSeparate
      (by rw [stack]; exact stackSeparate) (by rw [stack]; exact stackBound)
      (intern_search_code code frame) copyEntry.entry actualBound initial
  obtain ⟨ignored,ignoredRun,ignoredEvents,ignoredPost,allActual⟩ :=
    intern_missing_copy_return_execution rep tokenRep scanRep missing nonempty scratchWord copyEntry code cs ss es
      forward sourceEnd destinationEnd codeSeparate tokenSeparate stackSeparate stackBound fields empty world
  have post := (allActual (internCopyReturn current)
    (ArchitectureCore.base_steps_lift (admitted_empty_prefix_runtime actualPrefix rfl))).2
  exact ⟨actualPrefix,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternNewNameCopyDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternNewNameCopyDraft.admitted_intern_new_name_copy_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedReadTokenReadyDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReadCallerDraft FirmwareAdmittedTokenCpuPrefixDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts are READcaller57, TokenCpu81,
GetTokenEntryResources and AdmittedPrefixAppendKernelCheck. Ready at88 is a
conclusion of the real CALL and MOV; it is never an assumed scanner result. -/
theorem admitted_read_caller_token_ready_two_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish allowance ceiling : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (room : 32768+4*semantic.data.next+allowance+1<65536)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      2 before (getTokenEnter (getObjectTokenCall before)) world world [] ∧
    TokenLoopReady semantic (getTokenEnter (getObjectTokenCall before))
      (32768+4*semantic.data.next) [] records finish allowance ∧
    (getTokenEnter (getObjectTokenCall before)).ip=88 ∧
    ((getTokenEnter (getObjectTokenCall before)).regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    Compatible (getTokenEnter (getObjectTokenCall before)) world := by
  obtain ⟨callPrefix,prepared,callStep,callFrame,callCompatible⟩ :=
    admitted_read_token_call_prefix transport rep scan code entry forward cs es ss lower upper
      fields tableSeparate zero bounded initial
  have calledBound : ((getObjectTokenCall before).regs .sp).toNat≤ceiling := by
    rw [prepared.stackNat]
    omega
  obtain ⟨enterPrefix,entered,enterCode,enterCompatible⟩ :=
    admitted_token_enter_one_prefix transport prepared.code prepared.entry calledBound callCompatible
  have ready := get_token_enter_ready prepared.representation prepared.symbols prepared.code entered room
    prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate
  have stack : ((getTokenEnter (getObjectTokenCall before)).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [entered.registers .sp (by decide),prepared.stackNat]
  exact ⟨by simpa only [List.nil_append] using callPrefix.append_prefix enterPrefix,
    ready,entered.entry,stack,enterCompatible⟩

end SectorLisp.X86.FirmwareAdmittedReadTokenReadyDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenReadyDraft.admitted_read_caller_token_ready_two_prefix


namespace SectorLisp.X86.FirmwareAdmittedTokenDecisionPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenDecisionStageDraft

/- NONIMPORT / SOURCE_ONLY. Current stage55, GetTokenDecision and PrefixAppend.
Branch counts and targets are derived from actual original AL/DL; no desired
loop/stop result is requested from the caller. -/
theorem admitted_token_decision_full_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=105)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (tokenDecisionCount (readByteReg before .al)) before (tokenDecisionState before) world world [] ∧
    RuntimeCodeLoaded (tokenDecisionState before) ∧ TokenDecisionPost before (tokenDecisionState before) ∧
    Compatible (tokenDecisionState before) world := by
  obtain ⟨first,firstCode,one,oneCompatible⟩ :=
    admitted_token_decision_stage_two_prefix transport .space code entry bounded initial
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (tokenDecisionCount (readByteReg before .al)) before (tokenDecisionState before) world world [] := by
    by_cases space : (readByteReg before .al).toNat≤32
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using first
    · have oneIp : (tokenStageJump .space before).ip=109 := by
        simpa [tokenStageTarget,tokenStageTest,space] using one.entry
      have oneBound : ((tokenStageJump .space before).regs .sp).toNat≤ceiling := by
        rw [one.registers]
        exact bounded
      obtain ⟨second,secondCode,two,twoCompatible⟩ :=
        admitted_token_decision_stage_two_prefix transport .paren firstCode oneIp oneBound oneCompatible
      have oneAl : readByteReg (tokenStageJump .space before) .al=readByteReg before .al := by
        unfold readByteReg
        rw [one.registers]
      have combined : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
          4 before (tokenStageJump .paren (tokenStageJump .space before)) world world [] := by
        simpa only [List.nil_append] using first.append_prefix second
      by_cases paren : (readByteReg before .al).toNat≤41
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,
          tokenDecisionTwo,tokenDecisionOne] using combined
      · have twoIp : (tokenStageJump .paren (tokenStageJump .space before)).ip=113 := by
          simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using two.entry
        have twoBound : ((tokenStageJump .paren (tokenStageJump .space before)).regs .sp).toNat≤ceiling := by
          rw [two.registers,one.registers]
          exact bounded
        obtain ⟨third,thirdCode,three,threeCompatible⟩ := admitted_token_decision_stage_two_prefix
          transport .lookahead secondCode twoIp twoBound twoCompatible
        have combinedThree : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
            6 before (tokenStageJump .lookahead (tokenStageJump .paren (tokenStageJump .space before))) world world [] := by
          simpa only [List.nil_append] using combined.append_prefix third
        simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using combinedThree
  have full := get_token_decision_execution code entry world
  exact ⟨actualPrefix,full.2.2.1,full.2.2.2.1,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenDecisionPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenDecisionPrefixDraft.admitted_token_decision_full_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Actual MOV[DI],BH/XCHG/RET. The token and
return word come from original RAM; no desired return address is assumed. -/
theorem admitted_token_return_three_first_stop
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch : Nat} {token : List Byte}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (zero : readByteReg before .bh=0) (code : RuntimeCodeLoaded before) (entry : before.ip=118)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (high : 32768+4*semantic.data.next≤(before.regs .di).toNat)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      3 before (getTokenReturn before) world world [] ∧
    AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      3 before (getTokenReturn before) world world [] ∧
    GetTokenReturnPost semantic before (getTokenReturn before) scratch token ∧
    ((getTokenReturn before).regs .sp).toNat=(before.regs .sp).toNat+2 ∧
    Compatible (getTokenReturn before) world := by
  have terminated := get_token_terminate_execution code entry world
  have termPost := terminated.2.2.1
  have termCode := get_token_terminate_code code cs rep.heap.ds (by omega)
  have restoreCode : RuntimeCodeLoaded (getTokenRestore before) := termCode
  have restoreIp : (getTokenRestore before).ip=121 := by
    change (getTokenTerminate before).ip+1=121
    rw [termPost.entry]
    rfl
  have termSp : (getTokenTerminate before).regs .sp=before.regs .sp := congrFun termPost.registers .sp
  have restoreSp : (getTokenRestore before).regs .sp=(getTokenTerminate before).regs .sp := rfl
  have first : RuntimeCore.Step before (getTokenTerminate before) :=
    ⟨false,get_token_site_step code .terminate entry false⟩
  have second : RuntimeCore.Step (getTokenTerminate before) (getTokenRestore before) :=
    ⟨false,get_token_site_step termCode .restore termPost.entry false⟩
  have third : RuntimeCore.Step (getTokenRestore before) (getTokenReturn before) :=
    ⟨false,get_token_site_step restoreCode .returned restoreIp false⟩
  have frame1 : OutsideInterpreterWriteFrame before (getTokenTerminate before) := by
    intro point outside
    rw [get_token_terminate_memory]
    rw [rep.heap.ds]
    exact FirmwareCpuWriteFrameDraft.boot_byte_frame _ _ _ point outside
  have frame2 : OutsideInterpreterWriteFrame (getTokenTerminate before) (getTokenRestore before) := by
    intro point outside
    rfl
  have frame3 : OutsideInterpreterWriteFrame (getTokenRestore before) (getTokenReturn before) := by
    intro point outside
    rfl
  have active0 : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have active1 : ¬(before.regs .sp).toNat<((getTokenTerminate before).regs .sp).toNat := by rw [termSp]; omega
  have active2 : ¬(before.regs .sp).toNat<((getTokenRestore before).regs .sp).toNat := by rw [restoreSp,termSp]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      3 before (getTokenReturn before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.cpu active2 third frame3 (.zero _ _)))
  have full := get_token_return_execution rep prefixRep destination zero code entry cs ss high upper world
  have post := full.2.2.1
  have stack : ((getTokenReturn before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [post.stack,BitVec.toNat_add]
    have two : (2 : Word).toNat=2 := by decide
    rw [two]
    exact Nat.mod_eq_of_lt (by omega)
  have stopped : (before.regs .sp).toNat<((getTokenReturn before).regs .sp).toNat := by rw [stack]; omega
  have actualUntil : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      3 before (getTokenReturn before) world world [] :=
    .cpu active0 first frame1 (.cpu active1 second frame2 (.cpu active2 third frame3 (.done stopped)))
  exact ⟨actualPrefix,actualUntil,post,stack,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenReturnDraft.admitted_token_return_three_first_stop


namespace SectorLisp.X86.FirmwareAdmittedTokenReadyPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuPrefixDraft FirmwareAdmittedTokenStorePrefixDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts: current TokenCpu81/TokenStore66,
AdmittedPrefixAppendKernelCheck and GetTokenLoopPrefix. No future import. -/
theorem admitted_token_ready_keyboard_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish allowance ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (tokenLoopPrefixCount (readByteReg before .dl)) before
      (tokenLoopPrefixState auxiliary before) world world [] ∧
    TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish ∧
    RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
    (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp ∧
    Compatible (tokenLoopPrefixState auxiliary before) world := by
  obtain ⟨dispatch,dispatchPost,dispatchCode,dispatchCompatible⟩ :=
    admitted_token_repeat_dispatch_three_prefix transport ready.code entry bounded initial
  have middleSp := dispatchPost.registers .sp (by decide)
  have middleBound : ((getTokenLoopSkip before).regs .sp).toNat≤ceiling := by rw [middleSp]; exact bounded
  have full := get_token_loop_prefix_execution ready.representation ready.«prefix» ready.symbols
    ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward
    ready.cs ready.es ready.ss auxiliary world
  have post := full.2.2.2
  have stack := post.registers .sp (by decide) (by decide) (by decide)
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (tokenLoopPrefixCount (readByteReg before .dl)) before
      (tokenLoopPrefixState auxiliary before) world world [] := by
    by_cases space : (readByteReg before .dl).toNat≤32
    · have middleIp : (getTokenLoopSkip before).ip=96 := by
        simpa only [if_pos space] using dispatchPost.entry
      have zeroStep : RuntimeCore.Step (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) :=
        ⟨auxiliary,get_token_site_step dispatchCode .zero middleIp auxiliary⟩
      have zeroFrame : OutsideInterpreterWriteFrame (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) := by
        intro point outside
        rfl
      have active : ¬ceiling<((getTokenLoopSkip before).regs .sp).toNat := by omega
      have tail : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
          1 (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) world world [] :=
        .cpu active zeroStep zeroFrame (.zero _ _)
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_pos space,List.nil_append] using
        dispatch.append_prefix tail
    · have middleIp : (getTokenLoopSkip before).ip=94 := by
        simpa only [if_neg space] using dispatchPost.entry
      have middleCs := (congrFun dispatchPost.segments .cs).trans ready.cs
      have middleEs := (congrFun dispatchPost.segments .es).trans ready.es
      have high := ready.heapSeparate
      have codeSeparate : 471≤((getTokenLoopSkip before).regs .di).toNat := by
        rw [dispatchPost.registers .di (by decide)]
        omega
      obtain ⟨tail,tailPost,tailCode,tailStack,tailCompatible⟩ := admitted_token_store_three_prefix
        transport dispatchCode middleIp (dispatchPost.direction.trans ready.forward)
        middleCs middleEs codeSeparate auxiliary middleBound dispatchCompatible
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_neg space,List.nil_append] using
        dispatch.append_prefix tail
  exact ⟨actualPrefix,post,full.2.2.1,stack,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenReadyPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenReadyPrefixDraft.admitted_token_ready_keyboard_prefix



namespace SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft

open AssemblyPrinter

/- SOURCE_ONLY / UNCOMPILED. Pure composition after an actual character
post is obtained; the constructive consumer supplies that post internally. -/
end SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft.token_echo_full_post_of_actual_character



namespace SectorLisp.X86.FirmwareAdmittedGetListConsWholeCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListHeadCallerCurrentDraft FirmwareAdmittedGetListWholeTailCurrentDraft
open FirmwareAdmittedGetListConsCurrentDraft

/- NONIMPORT / SOURCE_ONLY. The two admitted child runs/posts/spare are the
explicit recursive induction results. Real head CALL1/tail PUSH+CALL2/Cons8
are constructed from original whole resources, then appended at the original
parent boundary. Full raw calibration consumes only forward projections of
the already constructed actual child paths. No new recursive success oracle. -/
theorem admitted_get_list_cons_whole_first_return {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState}
    {before headReturn tailReturn : State} {world headWorld tailWorld : BiosWorld}
    {scratch : Nat} {token : List Byte} {head tail : Ptr} {limit : Nat}
    {headBudget tailBudget headCount tailCount : Nat} {headEvents tailEvents : List BiosEvent}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before scratch token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (high : 32768≤scratch)
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (headRun : AdmittedBiosUntil Protected
      (fun st => ((getListObjectCall before).regs .sp).toNat<(st.regs .sp).toNat) headCount (getListObjectCall before) headReturn world headWorld headEvents)
    (headPost : ReaderProcedurePost input headState (getListObjectCall before) headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (tailRun : AdmittedBiosUntil Protected
      (fun st => ((getListTailCall headReturn).regs .sp).toNat<(st.regs .sp).toNat) tailCount (getListTailCall headReturn) tailReturn headWorld tailWorld tailEvents)
    (tailPost : ReaderProcedurePost headState tailState (getListTailCall headReturn) tailReturn tailWorld tail)
    (tailSpare : ReaderSpareBytes tailReturn tailState.finish limit)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (bx : before.regs .bx=2) :
    AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      (1+headCount+2+tailCount+8) before (getListCons tailReturn) world tailWorld (headEvents++tailEvents) ∧
    ArchitectureCore.Steps (1+headCount+2+tailCount+8) before (getListCons tailReturn) ∧
      BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
        world tailWorld (headEvents++tailEvents) ∧
      ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
        before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) ∧
      ReaderSpareBytes (getListCons tailReturn) (AssemblyReader.allocState tailState head tail).finish limit ∧ Compatible (getListCons tailReturn) tailWorld := by
  have headSemantic := AssemblyReader.object_stack_semantics headCertificate
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have headNames := AssemblyReader.read_object_name_frame headSemantic
  have tailNames := AssemblyReader.read_list_name_frame tailSemantic
  have limitFloor := whole.names.limitFloor
  have finalWithin : tailState.finish≤limit := whole.names.within
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have lower : 514≤(before.regs .sp).toNat := by omega
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have tableSeparate : input.finish<(before.regs .sp).toNat-2 := by
    have monotone := Nat.le_trans headNames.1 tailNames.1
    omega
  have headEntry := get_list_object_reader_entry rep tokenRep code entry high cs ss lower
    whole.resources.stackUpper fields tableSeparate
  have tailEntry := get_list_whole_tail_entry headCertificate tailCertificate whole headEntry.1 headPost headSpare
    forward cs es ss bx
  have headFrame := get_list_head_return_bridge headEntry.1 headPost
  have headUpper : (headReturn.regs .sp).toNat+1<32768 := by
    rw [headFrame.stack]
    exact whole.resources.stackUpper
  have tailFrame := get_list_tail_procedure_bridge tailEntry.1 tailSemantic tailPost headUpper
  have beforeLower : 4≤(headReturn.regs .sp).toNat := by
    have bound := tailEntry.1.lower
    rw [tailEntry.1.stackNat] at bound
    omega
  have stackNat : (tailReturn.regs .sp).toNat=(headReturn.regs .sp).toNat-2 := by
    rw [tailFrame.stack]
    exact word_decrement_toNat _ 2 (by omega)
  have consLower : 512≤(tailReturn.regs .sp).toNat := by
    have bound := tailEntry.1.lower
    rw [tailEntry.1.stackNat] at bound
    rw [stackNat]
    omega
  have consUpper : (tailReturn.regs .sp).toNat+3<32768 := by rw [stackNat]; omega
  have consRoom : tailState.eval.data.next+1<8192 := whole.resources.heap
  have preserved := get_list_cons_spare_bytes tailSpare tailFrame.representation.evaluation consRoom
    (tailFrame.bx.trans (headFrame.bx.trans bx)) tailFrame.cs tailFrame.ss consLower consUpper
  obtain ⟨headCall,headCallPost,headStep,headOutside,headCallCompatible⟩ :=
    admitted_get_list_object_call_prefix transport rep.evaluation tokenRep rep.symbols high code entry cs ss
      lower whole.resources.stackUpper fields tableSeparate (Nat.le_refl _) initial
  have headIncluded : ∀ st : State, (before.regs .sp).toNat<(st.regs .sp).toNat →
      ((getListObjectCall before).regs .sp).toNat<(st.regs .sp).toNat := by
    intro st hit
    rw [headEntry.1.stackNat]
    omega
  have headPrefix := admitted_child_until_parent_prefix headIncluded headRun
  have headCompatible := admitted_until_compatible_new transport headRun headCallCompatible
  have headBounded : (headReturn.regs .sp).toNat≤(before.regs .sp).toNat := by
    simpa only [headFrame.stack] using (Nat.le_refl (before.regs .sp).toNat)
  obtain ⟨tailCall,tailCallCompatible,tailCallPost,tailRep,tailWhole,tailInputSpare⟩ :=
    admitted_get_list_whole_tail_entry transport headBounded headCompatible headCertificate tailCertificate whole
      headEntry.1 headPost headSpare forward cs es ss bx
  have tailIncluded : ∀ st : State, (before.regs .sp).toNat<(st.regs .sp).toNat →
      ((getListTailCall headReturn).regs .sp).toNat<(st.regs .sp).toNat := by
    intro st hit
    rw [tailCallPost.stackNat,headFrame.stack]
    omega
  have tailPrefix := admitted_child_until_parent_prefix tailIncluded tailRun
  have tailCompatible := admitted_until_compatible_new transport tailRun tailCallCompatible
  obtain ⟨consUntil,consPost,consSteps,consBios,consCompatible⟩ :=
    admitted_get_list_cons_eight_first_return transport tailFrame.representation.evaluation tailFrame.savedHead
      tailFrame.tailWord tailFrame.headBound tailFrame.tailBound tailFrame.code tailFrame.entry consRoom
      (tailFrame.bx.trans (headFrame.bx.trans bx)) tailFrame.cs tailFrame.ss consLower consUpper tailCompatible
  have consBoundary : (tailReturn.regs .sp).toNat+2=(before.regs .sp).toNat := by
    rw [stackNat,headFrame.stack]
    have bound := tailEntry.1.lower
    rw [tailEntry.1.stackNat,headFrame.stack] at bound
    omega
  have consSuffix : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      8 tailReturn (getListCons tailReturn) tailWorld tailWorld [] := by
    simpa only [consBoundary] using consUntil
  have wholeRun : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      (1+headCount+2+tailCount+8) before (getListCons tailReturn) world tailWorld (headEvents++tailEvents) := by
    simpa only [List.nil_append,List.append_nil] using
      (((headCall.append_prefix headPrefix).append_prefix tailCall).append_prefix tailPrefix).append_until consSuffix
  have models := admitted_until_actual_models wholeRun
  have headModels := admitted_until_actual_models headRun
  have tailModels := admitted_until_actual_models tailRun
  have calibrated := get_list_cons_whole_execution rep tokenRep code entry high headCertificate tailCertificate
    whole headModels.1 headPost headSpare tailModels.1 tailPost tailSpare forward cs es ss bx
  exact ⟨wholeRun,models.2,models.1,calibrated.2.2.1,preserved,consCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListConsWholeCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListConsWholeCurrentDraft.admitted_get_list_cons_whole_first_return


namespace SectorLisp.X86.FirmwareAdmittedInternMissingTerminalDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCandidatePrefixDraft

/- NONIMPORT: genuine candidate6 r1619a + original InternMissingSearch/InternSearchFrames.
The terminal byte is supplied by original SymbolScanRep.terminal, not a new empty-RAM goal premise. -/
private theorem missing_search_input {base current : State} {scratch : Nat} {token : List Byte}
    (frame : InternSearchFrame base current)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (zero : readByteReg base .bh = 0) :
    loadWord current .ss (current.regs .sp) = BitVec.ofNat 16 scratch ∧
      current.regs .bp = BitVec.ofNat 16 (token.length+1) ∧
      current.segments .es = current.segments .ds ∧ current.flags.direction = false ∧ readByteReg current .bh = 0 := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(frame.registers .bp (by decide) (by decide) (by decide) (by decide)).trans count,
    ?_,frame.direction.trans forward,?_⟩
  · simpa [loadWord,stack,frame.memory,frame.segments] using saved
  · rw [frame.segments]
    exact es
  · unfold readByteReg
    simp only [byteRegWord]
    rw [frame.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact zero

theorem admitted_intern_missing_terminal_six_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {base current : State} {world : BiosWorld} {ceiling scratch finish : Nat} {token : List Byte}
    (empty : base.memory (physical (base.segments .ds) (BitVec.ofNat 16 finish))=0)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (count : base.regs .bp=BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (frame : InternSearchFrame base current) (entry : current.ip=197)
    (destination : current.regs .di=BitVec.ofNat 16 finish)
    (upper : (base.regs .sp).toNat+3<32768) (bounded : (base.regs .sp).toNat+2≤ceiling)
    (initial : Compatible current world) :
    ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      6 current out world world [] ∧ RuntimeCodeLoaded out ∧
      InternMissingCopyEntryPost base out scratch finish token ∧ Compatible out world := by
  have input := missing_search_input frame saved count es forward zero
  have actualEmpty : current.memory (physical (current.segments .ds) (current.regs .di)) = 0 := by
    rw [destination,frame.memory,frame.segments]
    exact empty
  have compose : ∀ out : State, InternCandidatePreludePost current out →
      InternMissingCopyEntryPost base out scratch finish token := by
    intro out post
    have fullFrame : InternSearchFrame base out :=
      ⟨post.memory.trans frame.memory,post.segments.trans frame.segments,
        fun reg notDi notAx notSi notCx => (post.registers reg notSi notCx notAx).trans
          (frame.registers reg notDi notAx notSi notCx),
        post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,post.trap.trans frame.trap⟩
    refine ⟨fullFrame,?_,post.source.trans input.1,
      (post.registers .di (by decide) (by decide) (by decide)).trans destination,
      post.candidate.trans destination,post.counter.trans input.2.1,?_⟩
    · rw [post.entry]
      simp only [if_pos actualEmpty]
    · simpa [loadWord,post.memory,post.segments,post.stack] using input.1
  have currentSp : current.regs .sp=base.regs .sp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  have currentUpper : (current.regs .sp).toNat+3<32768 := by rw [currentSp]; exact upper
  have currentBound : (current.regs .sp).toNat+2≤ceiling := by rw [currentSp]; exact bounded
  obtain ⟨actualPrefix,finalCode,post,compatible⟩ := admitted_intern_candidate_six_prefix transport
    (intern_search_code code frame) entry input.2.2.2.2 currentUpper currentBound initial
  exact ⟨internCandidateTail4 (internCandidateReload2 current),actualPrefix,finalCode,
    compose _ post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternMissingTerminalDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternMissingTerminalDraft.admitted_intern_missing_terminal_six_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternMatchedPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCandidatePrefixDraft FirmwareAdmittedInternComparePrefixDraft
open FirmwareAdmittedInternReturnPrefixDraft FirmwareAdmittedEmptyCpuPrefixDraft

/- NONIMPORT exact parents: candidate6 r1619a, compare2 r1626a, return2 r1630a,
emptyCPU23 r1632a, public PrefixAppend, original InternCandidate/TokenCompare.
The private pure input derivation below is copied from original InternCandidate. -/
private theorem candidate_first_nonzero {st : State} {symbol : Nat} {name : List Byte}
    (candidate : SymbolName st symbol name) (nonempty : name ≠ []) :
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) ≠ 0 := by
  cases names : name with
  | nil => exact False.elim (nonempty names)
  | cons byte rest =>
    have first := candidate.bytes 0 (by rw [names]; simp)
    have different := candidate.nonzero byte (by rw [names]; simp)
    have actual : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) = byte := by
      simpa [names] using first
    intro zero
    exact different (actual.symm.trans zero)

private structure CandidateCompareReady (st : State) (scratch symbol : Nat)
    (tokenName candidateName : List Byte) : Prop where
  token : ScratchTokenRep st scratch tokenName
  name : SymbolName st symbol candidateName
  code : RuntimeCodeLoaded st
  entry : st.ip = 207
  source : st.regs .si = BitVec.ofNat 16 scratch
  destination : st.regs .di = BitVec.ofNat 16 symbol
  candidate : st.regs .ax = BitVec.ofNat 16 symbol
  saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch
  count : st.regs .cx = BitVec.ofNat 16 (tokenName.length+1)
  segments : st.segments .es = st.segments .ds
  direction : st.flags.direction = false

/-- All comparison premises follow from the six actual setup instructions
and represented nonempty candidate bytes. No chosen branch or match flag is
an input. The saved token pointer and BP count remain real entry words. -/
private theorem candidate_compare_ready {before prepared : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName)
    (candidate : SymbolName before symbol candidateName) (nonempty : candidateName ≠ [])
    (saved : loadWord before .ss (before.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : before.regs .di = BitVec.ofNat 16 symbol)
    (count : before.regs .bp = BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es = before.segments .ds)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (post : InternCandidatePreludePost before prepared) :
    CandidateCompareReady prepared scratch symbol tokenName candidateName := by
  have actualNonzero : before.memory (physical (before.segments .ds) (before.regs .di)) ≠ 0 := by
    rw [destination]
    exact candidate_first_nonzero candidate nonempty
  refine ⟨?_,?_,?_,?_,post.source.trans saved,
    (post.registers .di (by decide) (by decide) (by decide)).trans destination,
    post.candidate.trans destination,?_,post.counter.trans count,?_,post.direction.trans forward⟩
  · refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [post.memory,post.segments]
      exact token.bytes i inside
    · rw [post.memory,post.segments]
      exact token.terminator
  · apply symbolName_frame candidate
    intro i inside
    rw [post.memory,post.segments]
  · unfold RuntimeCodeLoaded
    rw [post.memory,post.segments]
    exact loaded
  · rw [post.entry]
    simp only [if_neg actualNonzero]
  · simpa [loadWord,post.memory,post.segments,post.stack] using saved
  · rw [post.segments]
    exact es

theorem admitted_intern_matching_candidate_ten_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep before scratch name) (candidate : SymbolName before symbol name)
    (nonempty : name≠[]) (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (count : before.regs .bp=BitVec.ofNat 16 (name.length+1))
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=197) (zero : readByteReg before .bh=0)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      10 before out world world [] ∧ RuntimeCodeLoaded out ∧
      InternCandidateMatchedPost before out scratch symbol ∧ Compatible out world := by
  obtain ⟨setup,setupCode,setupPost,setupCompatible⟩ :=
    admitted_intern_candidate_six_prefix transport code entry zero upper bounded initial
  let prepared := internCandidateTail4 (internCandidateReload2 before)
  have ready := candidate_compare_ready token candidate nonempty saved destination count es forward code setupPost
  have preparedBound : (prepared.regs .sp).toNat≤ceiling := by
    change ((internCandidateTail4 (internCandidateReload2 before)).regs .sp).toNat≤ceiling
    rw [setupPost.stack]
    omega
  obtain ⟨comparePrefix,compareCode,compareMemory,compareSegments,compareSp,compareIp,compareCompatible⟩ :=
    admitted_intern_compare_two_prefix transport ready.code ready.entry preparedBound setupCompatible
  obtain ⟨ignored,ignoredSteps,ignoredBios,ignoredPost,all⟩ :=
    intern_token_compare_execution ready.token ready.name ready.source ready.destination ready.segments
      ready.count ready.direction ready.code ready.entry world
  have compareStep : RuntimeCore.Step prepared (compared prepared) :=
    ⟨false,intern_site_step ready.code .compareName ready.entry false⟩
  have comparedPost := (all (compared prepared)
    (ArchitectureCore.base_steps_lift (RuntimeCore.Steps.succ compareStep (.zero _)))).2
  have returnIp : (comparedBranch prepared).ip=221 := by
    have matching : (compared (internCandidateTail4 (internCandidateReload2 before))).flags.zero=true :=
      comparedPost.equal
    rw [if_pos matching] at compareIp
    exact compareIp
  have returnSp : (comparedBranch prepared).regs .sp=before.regs .sp := compareSp.trans setupPost.stack
  have returnUpper : ((comparedBranch prepared).regs .sp).toNat+3<32768 := by rw [returnSp]; exact upper
  have returnBound : ((comparedBranch prepared).regs .sp).toNat+2≤ceiling := by rw [returnSp]; exact bounded
  obtain ⟨returnPrefix,returnCode,returnedCx,returnedIp,returnedSp,returnedRegs,returnedMemory,
    returnedSegments,returnedFlags,returnedNat,returnCompatible⟩ :=
    admitted_intern_return_two_prefix transport compareCode returnIp returnUpper returnBound compareCompatible
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      10 before (returned (comparedBranch prepared)) world world [] := by
    simpa only [List.nil_append] using (setup.append_prefix comparePrefix).append_prefix returnPrefix
  obtain ⟨ignoredOut,ignoredRun,ignoredEvents,ignoredResult,allActual⟩ :=
    intern_candidate_matched_execution token candidate nonempty saved destination count es forward code entry zero world
  have post := (allActual (returned (comparedBranch prepared))
    (ArchitectureCore.base_steps_lift (admitted_empty_prefix_runtime actualPrefix rfl))).2
  exact ⟨returned (comparedBranch prepared),actualPrefix,returnCode,post,returnCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternMatchedPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternMatchedPrefixDraft.admitted_intern_matching_candidate_ten_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternRejectedPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternComparePrefixDraft FirmwareAdmittedInternMismatchPrefixDraft
open FirmwareAdmittedInternScanLoopDraft FirmwareAdmittedInternJumpPrefixDraft FirmwareAdmittedEmptyCpuPrefixDraft

/- NONIMPORT. Genuine mismatch3 r1628a / finiteSCAN85 r1625a / RuntimeJMP37 r1629a /
emptyCPU23 r1632a + exact public InternCandidateSkipBudget, InternScanSuffix, PrefixAppend.
The byte-prefix/first-difference certificate below is derived by original represented-name semantics. -/
private theorem skip_budget_word_decrement (offset : Nat) (bound : offset+1 < 65536) :
    BitVec.ofNat 16 (offset+1)-1 = BitVec.ofNat 16 offset := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat = (BitVec.ofNat 16 offset).toNat
  have decrement : (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat =
      (BitVec.ofNat 16 (offset+1)).toNat-1 :=
    word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1 (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

theorem admitted_intern_rejected_fixed_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling symbol count matchedBytes : Nat}
    {candidateName : List Byte} (candidate : SymbolName before symbol candidateName)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (es : before.segments .es=before.segments .ds)
    (inside : matchedBytes<count) (cursorBound : matchedBytes≤candidateName.length)
    (lengthBound : count<65536) (counter : before.regs .cx=BitVec.ofNat 16 count)
    (matching : CompareBytesEqual before matchedBytes)
    (different : before.memory (physical (before.segments .ds) (before.regs .si+BitVec.ofNat 16 matchedBytes))≠
      before.memory (physical (before.segments .es) (before.regs .di+BitVec.ofNat 16 matchedBytes)))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before) (entry : before.ip=207)
    (auxiliary : Bool) (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (5+2*(candidateName.length-matchedBytes+1)) before out world world [] ∧
      RuntimeCodeLoaded out ∧ InternCandidateSkipPost before out (symbol+candidateName.length+1) ∧
      Compatible out world := by
  have compareStep : RuntimeCore.Step before (compared before) :=
    ⟨false,intern_site_step code .compareName entry false⟩
  have compareFrame : OutsideInterpreterWriteFrame before (compared before) := by
    intro point outside
    exact congrFun (repeCmpsbLoop_frame (before.regs .cx).toNat before).1 point
  have active : ¬ceiling<(before.regs .sp).toNat := by omega
  have comparePrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      1 before (compared before) world world [] := .cpu active compareStep compareFrame (.zero _ _)
  have compareSp : (compared before).regs .sp=before.regs .sp :=
    intern_repe_register_frame (before.regs .cx).toNat before .sp (by decide) (by decide) (by decide)
  obtain ⟨ignored,ignoredRun,ignoredBios,ignoredPost,all⟩ :=
    intern_compare_mismatch_execution code entry inside lengthBound forward counter matching different world
  have comparedPost := (all (compared before)
    (ArchitectureCore.base_steps_lift (RuntimeCore.Steps.succ compareStep (.zero _)))).2
  have compareCode : RuntimeCodeLoaded (compared before) := by
    unfold RuntimeCodeLoaded
    rw [comparedPost.memory,comparedPost.segments]
    exact code
  have compareBound : ((compared before).regs .sp).toNat≤ceiling := by rw [compareSp]; exact bounded
  obtain ⟨prepPrefix,prepCode,preparedPost,prepCompatible⟩ :=
    admitted_intern_mismatch_three_prefix transport compareCode comparedPost.entry comparedPost.different
      auxiliary compareBound (comparePrefix.compatible transport initial)
  let prepared := internMismatchPrep3 auxiliary (compared before)
  have preparedMemory : prepared.memory=before.memory := preparedPost.memory.trans comparedPost.memory
  have preparedSegments : prepared.segments=before.segments := preparedPost.segments.trans comparedPost.segments
  have represented : SymbolName prepared symbol candidateName := by
    apply symbolName_frame candidate
    intro i bound
    rw [preparedMemory,preparedSegments]
  have preparedEs : prepared.segments .es=prepared.segments .ds := by rw [preparedSegments]; exact es
  have preparedDestination : prepared.regs .di=BitVec.ofNat 16 (symbol+matchedBytes) := by
    rw [preparedPost.destination,comparedPost.destination,destination,BitVec.ofNat_add_ofNat]
    have bound : symbol+matchedBytes+1<65536 := by have nameBound := candidate.bound; omega
    simpa only [Nat.add_assoc] using skip_budget_word_decrement (symbol+matchedBytes) bound
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans (comparedPost.direction.trans forward)
  have preparedSp : prepared.regs .sp=before.regs .sp :=
    (preparedPost.registers .sp (by decide) (by decide)).trans compareSp
  have preparedBound : (prepared.regs .sp).toNat≤ceiling := by rw [preparedSp]; exact bounded
  obtain ⟨scanned,scanPrefix,scanCode,scanPost,scanCompatible⟩ :=
    admitted_intern_nul_scan_prefix transport (candidateName.length-matchedBytes) prepared
      (symbol_name_nul_scan_suffix represented cursorBound preparedDestination preparedEs)
      prepCode preparedPost.entry preparedForward preparedPost.accumulator preparedBound prepCompatible
  have scannedBound : (scanned.regs .sp).toNat≤ceiling := by
    rw [scanPost.registers .sp (by decide)]
    exact preparedBound
  obtain ⟨jumpPrefix,jumpCode,jumpIp,jumpRegs,jumpMemory,jumpSegments,jumpFlags,jumpCompatible⟩ :=
    admitted_intern_jump_one_prefix transport scanCode scanPost.entry scannedBound scanCompatible
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (5+2*(candidateName.length-matchedBytes+1)) before (internCandidateJump scanned) world world [] := by
    have joined := ((comparePrefix.append_prefix prepPrefix).append_prefix scanPrefix).append_prefix jumpPrefix
    have index : 1+3+2*(candidateName.length-matchedBytes+1)+1=
        5+2*(candidateName.length-matchedBytes+1) := by omega
    rw [index] at joined
    exact joined
  obtain ⟨ignoredOut,ignoredSteps,ignoredEvents,ignoredResult,allActual⟩ :=
    intern_candidate_skip_fixed_execution candidate destination es inside cursorBound lengthBound counter
      matching different forward code entry world
  have post := (allActual (internCandidateJump scanned)
    (ArchitectureCore.base_steps_lift (admitted_empty_prefix_runtime actualPrefix rfl))).2
  exact ⟨internCandidateJump scanned,actualPrefix,jumpCode,post,jumpCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternRejectedPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternRejectedPrefixDraft.admitted_intern_rejected_fixed_prefix


namespace SectorLisp.X86.FirmwareAdmittedKeyboardAvailabilityDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Explicit independent keyboard
ENVIRONMENT INPUT only at originalINT98/AH0 with a nonempty actual key queue.
The witness carries a first-outer-IRET body, service, ABI and protected bytes,
not a token, Reader return or successful interpreter result. No inhabitant or
physical firmware availability is claimed. Empty queues are not promised a key. -/
structure AdmittedKeyboardAvailability (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop) : Prop where
  provide : ∀ {before : State} {world : BiosWorld},
    RuntimeCodeLoaded before → before.ip=98 → InterruptLayout before →
    before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.flags.direction=false →
    readByteReg before .ah=0 → world.keys≠[] → Compatible before world →
    Nonempty (AdmittedKeyboardFirmwareWitness Protected before world)

/-- At an actual valid98 request, the restricted independent witness provides
only the genuine service chunk and its complete keyboard post. It does not
pretend that100 is an interpreter first return or finish the token loop. -/
theorem admitted_keyboard_request_available_call
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (availability : AdmittedKeyboardAvailability Compatible Protected)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (ds : before.segments .ds=0x7c0) (direction : before.flags.direction=false)
    (function : readByteReg before .ah=0) (keys : world.keys≠[])
    (initial : Compatible before world) :
    ∃ witness : AdmittedKeyboardFirmwareWitness Protected before world,
      AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
        world witness.after (.keyboard witness.key) ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after := by
  obtain ⟨witness⟩ := availability.provide code entry layout cs ds direction function keys initial
  obtain ⟨call,post⟩ := admitted_keyboard_firmware_witness_call witness layout code entry
  exact ⟨witness,call,post⟩

end SectorLisp.X86.FirmwareAdmittedKeyboardAvailabilityDraft

#print axioms SectorLisp.X86.FirmwareAdmittedKeyboardAvailabilityDraft.admitted_keyboard_request_available_call


namespace SectorLisp.X86.FirmwareAdmittedInternRejectedSetupDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCandidatePrefixDraft FirmwareAdmittedInternRejectedPrefixDraft

/- NONIMPORT: candidate6 r1619a + rejectedFixed97 r1635a + public PrefixAppend.
Original pure represented-input derivation is copied from InternCandidateRejectFixed. -/
private theorem fixed_rejected_candidate_first_nonzero {st : State} {symbol : Nat} {name : List Byte}
    (candidate : SymbolName st symbol name) (nonempty : name ≠ []) :
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) ≠ 0 := by
  cases names : name with
  | nil => exact False.elim (nonempty names)
  | cons byte rest =>
    have first := candidate.bytes 0 (by rw [names]; simp)
    have different := candidate.nonzero byte (by rw [names]; simp)
    have actual : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) = byte := by
      simpa [names] using first
    intro zero
    exact different (actual.symm.trans zero)

private structure FixedRejectedCandidateCompareReady (st : State) (scratch symbol : Nat)
    (tokenName candidateName : List Byte) : Prop where
  token : ScratchTokenRep st scratch tokenName
  name : SymbolName st symbol candidateName
  code : RuntimeCodeLoaded st
  entry : st.ip = 207
  source : st.regs .si = BitVec.ofNat 16 scratch
  destination : st.regs .di = BitVec.ofNat 16 symbol
  candidate : st.regs .ax = BitVec.ofNat 16 symbol
  saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch
  count : st.regs .cx = BitVec.ofNat 16 (tokenName.length+1)
  segments : st.segments .es = st.segments .ds
  direction : st.flags.direction = false

/-- All comparison premises follow from the six actual setup instructions
and represented nonempty candidate bytes. No chosen branch or match flag is
an input. The saved token pointer and BP count remain real entry words. -/
private theorem fixed_rejected_candidate_compare_ready {before prepared : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName)
    (candidate : SymbolName before symbol candidateName) (nonempty : candidateName ≠ [])
    (saved : loadWord before .ss (before.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : before.regs .di = BitVec.ofNat 16 symbol)
    (count : before.regs .bp = BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es = before.segments .ds)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (post : InternCandidatePreludePost before prepared) :
    FixedRejectedCandidateCompareReady prepared scratch symbol tokenName candidateName := by
  have actualNonzero : before.memory (physical (before.segments .ds) (before.regs .di)) ≠ 0 := by
    rw [destination]
    exact fixed_rejected_candidate_first_nonzero candidate nonempty
  refine ⟨?_,?_,?_,?_,post.source.trans saved,
    (post.registers .di (by decide) (by decide) (by decide)).trans destination,
    post.candidate.trans destination,?_,post.counter.trans count,?_,post.direction.trans forward⟩
  · refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [post.memory,post.segments]
      exact token.bytes i inside
    · rw [post.memory,post.segments]
      exact token.terminator
  · apply symbolName_frame candidate
    intro i inside
    rw [post.memory,post.segments]
  · unfold RuntimeCodeLoaded
    rw [post.memory,post.segments]
    exact loaded
  · rw [post.entry]
    simp only [if_neg actualNonzero]
  · simpa [loadWord,post.memory,post.segments,post.stack] using saved
  · rw [post.segments]
    exact es

theorem admitted_intern_rejected_candidate_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before : State} {world : BiosWorld} {ceiling scratch symbol matchedBytes : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName) (candidate : SymbolName before symbol candidateName)
    (nonempty : candidateName≠[]) (inside : matchedBytes<tokenName.length+1)
    (cursorBound : matchedBytes≤candidateName.length)
    (prefixBytes : ∀ i, i<matchedBytes →
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i)))=
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+i))))
    (differentBytes : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+matchedBytes)))≠
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+matchedBytes))))
    (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (count : before.regs .bp=BitVec.ofNat 16 (tokenName.length+1)) (lengthBound : tokenName.length+1<65536)
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=197) (zero : readByteReg before .bh=0)
    (auxiliary : Bool) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (initial : Compatible before world) :
    ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (11+2*(candidateName.length-matchedBytes+1)) before out world world [] ∧
      RuntimeCodeLoaded out ∧ InternCandidateSkipPost before out (symbol+candidateName.length+1) ∧ Compatible out world := by
  obtain ⟨setup,setupCode,setupPost,setupCompatible⟩ :=
    admitted_intern_candidate_six_prefix transport code entry zero upper bounded initial
  let prepared := internCandidateTail4 (internCandidateReload2 before)
  have ready := fixed_rejected_candidate_compare_ready token candidate nonempty saved destination count es forward code setupPost
  have compareMatching : CompareBytesEqual prepared matchedBytes := by
    have currentSource : prepared.regs .si = BitVec.ofNat 16 scratch := ready.source
    have currentDestination : prepared.regs .di = BitVec.ofNat 16 symbol := ready.destination
    have currentEs : prepared.segments .es = prepared.segments .ds := ready.segments
    have currentMemory : prepared.memory = before.memory := setupPost.memory
    have currentSegments : prepared.segments = before.segments := setupPost.segments
    intro i bound
    rw [currentSource, currentDestination, currentEs, currentMemory, currentSegments]
    simpa only [BitVec.ofNat_add_ofNat] using prefixBytes i bound
  have compareDifferent : prepared.memory
      (physical (prepared.segments .ds) (prepared.regs .si+BitVec.ofNat 16 matchedBytes))≠
      prepared.memory (physical (prepared.segments .es) (prepared.regs .di+BitVec.ofNat 16 matchedBytes)) := by
    have currentSource : prepared.regs .si = BitVec.ofNat 16 scratch := ready.source
    have currentDestination : prepared.regs .di = BitVec.ofNat 16 symbol := ready.destination
    have currentEs : prepared.segments .es = prepared.segments .ds := ready.segments
    have currentMemory : prepared.memory = before.memory := setupPost.memory
    have currentSegments : prepared.segments = before.segments := setupPost.segments
    rw [currentSource, currentDestination, currentEs, currentMemory, currentSegments]
    simpa only [BitVec.ofNat_add_ofNat] using differentBytes
  have preparedBound : (prepared.regs .sp).toNat≤ceiling := by rw [setupPost.stack]; omega
  obtain ⟨out,tailPrefix,finalCode,tailPost,compatible⟩ :=
    admitted_intern_rejected_fixed_prefix transport ready.name ready.destination ready.segments inside cursorBound
      lengthBound ready.count compareMatching compareDifferent ready.direction ready.code ready.entry auxiliary
      preparedBound setupCompatible
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (11+2*(candidateName.length-matchedBytes+1)) before out world world [] := by
    have joined := setup.append_prefix tailPrefix
    have index : 6+(5+2*(candidateName.length-matchedBytes+1))=
        11+2*(candidateName.length-matchedBytes+1) := by omega
    rw [index] at joined
    exact joined
  have post : InternCandidateSkipPost before out (symbol+candidateName.length+1) := by
    refine ⟨tailPost.entry,tailPost.destination,tailPost.ax,?_,tailPost.memory.trans setupPost.memory,
      tailPost.segments.trans setupPost.segments,tailPost.direction.trans setupPost.direction,
      tailPost.interrupt.trans setupPost.interrupt,tailPost.trap.trans setupPost.trap⟩
    intro reg notDi notAx notSi notCx
    exact (tailPost.registers reg notDi notAx notSi notCx).trans (setupPost.registers reg notSi notCx notAx)
  exact ⟨out,actualPrefix,finalCode,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternRejectedSetupDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternRejectedSetupDraft.admitted_intern_rejected_candidate_prefix


namespace SectorLisp.X86.FirmwareAdmittedTokenKeyboardSupplyDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenReadyPrefixDraft FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts: current ready-prefix63 and root
restricted availability41. Nonempty keys is an independent actual world
condition. No token/reader result or successful service is a premise. -/
theorem admitted_token_ready_available_keyboard_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedKeyboardAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish allowance ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (keys : world.keys≠[])
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ witness : AdmittedKeyboardFirmwareWitness Protected (tokenLoopPrefixState auxiliary before) world,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        (tokenLoopPrefixCount (readByteReg before .dl)+(witness.firmwareCount+2))
        before (iretData witness.exited) world witness.after [.keyboard witness.key] ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish ∧
      GetTokenKeyboardPost (tokenLoopPrefixState auxiliary before) (iretData witness.exited)
        witness.key world witness.after ∧ Compatible (iretData witness.exited) witness.after := by
  obtain ⟨front,post,code,stack,compatible⟩ :=
    admitted_token_ready_keyboard_prefix transport ready entry auxiliary bounded initial
  have layout : InterruptLayout (tokenLoopPrefixState auxiliary before) :=
    ⟨(congrFun post.segments .ss).trans ready.ss,by rw [stack]; have h := ready.lower; omega,
      by rw [stack]; exact ready.upper⟩
  have cs := (congrFun post.segments .cs).trans ready.cs
  have ds := (congrFun post.segments .ds).trans ready.representation.heap.ds
  have direction := post.direction.trans ready.forward
  have function : readByteReg (tokenLoopPrefixState auxiliary before) .ah=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,if_true,post.function]
    rfl
  obtain ⟨witness,call,keyboardPost⟩ := admitted_keyboard_request_available_call availability
    code post.entry layout cs ds direction function keys compatible
  have active : ¬ceiling<((tokenLoopPrefixState auxiliary before).regs .sp).toNat := by
    rw [stack]
    omega
  have servicePrefix : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      (witness.firmwareCount+2) (tokenLoopPrefixState auxiliary before)
      (iretData witness.exited) world witness.after [.keyboard witness.key] := by
    simpa only [Nat.add_zero] using AdmittedBiosPrefix.service active call
      (AdmittedBiosPrefix.zero (iretData witness.exited) witness.after)
  exact ⟨witness,by simpa only [List.nil_append] using front.append_prefix servicePrefix,
    post,keyboardPost,transport.service compatible call⟩

end SectorLisp.X86.FirmwareAdmittedTokenKeyboardSupplyDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenKeyboardSupplyDraft.admitted_token_ready_available_keyboard_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternMissingPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternMissingTerminalDraft FirmwareAdmittedInternRejectedSetupDraft

/- NONIMPORT exact genuine parents: terminal70 r1640a / rejected125 r1636a / PrefixAppend.
The memory-derived first-mismatch cursor is selected before quantifying current machine states,
exactly as original InternOrderedSearch; no recursive successful-machine premise is added. -/
private theorem ordered_search_input {base current : State} {scratch : Nat} {token : List Byte}
    (frame : InternSearchFrame base current)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (zero : readByteReg base .bh = 0) :
    loadWord current .ss (current.regs .sp) = BitVec.ofNat 16 scratch ∧
      current.regs .bp = BitVec.ofNat 16 (token.length+1) ∧
      current.segments .es = current.segments .ds ∧ current.flags.direction = false ∧ readByteReg current .bh = 0 := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(frame.registers .bp (by decide) (by decide) (by decide) (by decide)).trans count,
    ?_,frame.direction.trans forward,?_⟩
  · simpa [loadWord,stack,frame.memory,frame.segments] using saved
  · rw [frame.segments]
    exact es
  · unfold readByteReg
    simp only [byteRegWord]
    rw [frame.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact zero

theorem admitted_intern_missing_search_uniform_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {base : State} {world : BiosWorld} {ceiling scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (missing : firstInitialName token records=none)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (count : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (upper : (base.regs .sp).toNat+3<32768) (bounded : (base.regs .sp).toNat+2≤ceiling) :
    ∃ steps : Nat, ∀ current : State, InternSearchFrame base current → current.ip=197 →
      current.regs .di=BitVec.ofNat 16 start → Compatible current world →
      ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        steps current out world world [] ∧ RuntimeCodeLoaded out ∧
        InternMissingCopyEntryPost base out scratch finish token ∧ Compatible out world := by
  revert scan missing
  induction records generalizing start with
  | nil =>
    intro scan missing
    have same : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
    subst start
    refine ⟨6,?_⟩
    intro current frame entry destination initial
    exact admitted_intern_missing_terminal_six_prefix transport scan.terminal saved count es forward code zero
      frame entry destination upper bounded initial
  | cons head rest ih =>
    intro scan missing
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest=none := by simpa only [firstInitialName,if_neg equal] using missing
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      obtain ⟨tailSteps,tailMachine⟩ := ih tailScan later
      let byteInput := setReg (setReg base .si (BitVec.ofNat 16 scratch)) .di (BitVec.ofNat 16 offset)
      have source : byteInput.regs .si = BitVec.ofNat 16 scratch := by simp [byteInput,setReg]
      have destination : byteInput.regs .di = BitVec.ofNat 16 offset := by simp [byteInput,setReg]
      have inputEs : byteInput.segments .es = byteInput.segments .ds := es
      have inputToken : ScratchTokenRep byteInput scratch token :=
        ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
      have inputName : SymbolName byteInput offset name :=
        ⟨represented.1.bound,represented.1.nonzero,represented.1.bytes,represented.1.terminator⟩
      obtain ⟨matchedBytes,inside,cursorBound,matching,different⟩ := intern_token_first_mismatch
        (st := byteInput) inputToken inputName source destination inputEs (Ne.symm equal)
      have prefixBytes : ∀ i, i < matchedBytes →
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+i))) =
            base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+i))) := by
        intro i bounded
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using matching i bounded
      have differentBytes : base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+matchedBytes))) ≠
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+matchedBytes))) := by
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using different
      let rejectedSteps := 11+2*(name.length-matchedBytes+1)
      refine ⟨rejectedSteps+tailSteps,?_⟩
      intro current frame entry currentDestination initial
      have input := ordered_search_input frame saved count es forward zero
      have currentSp : current.regs .sp=base.regs .sp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have currentUpper : (current.regs .sp).toNat+3<32768 := by rw [currentSp]; exact upper
      have currentBound : (current.regs .sp).toNat+2≤ceiling := by rw [currentSp]; exact bounded
      obtain ⟨next,rejectPrefix,rejectCode,rejectPost,rejectCompatible⟩ := admitted_intern_rejected_candidate_prefix transport
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2 inside cursorBound
        (by intro i bound; simpa only [frame.memory,frame.segments] using prefixBytes i bound)
        (by simpa only [frame.memory,frame.segments] using differentBytes)
        input.1 (by rw [parsed.1]; exact currentDestination) input.2.1 countBound input.2.2.1 input.2.2.2.1
        (intern_search_code code frame) entry input.2.2.2.2 false currentUpper currentBound initial
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨out,tailPrefix,finalCode,post,compatible⟩ :=
        tailMachine next nextFrame rejectPost.entry nextDestination rejectCompatible
      exact ⟨out,by simpa only [List.nil_append] using rejectPrefix.append_prefix tailPrefix,finalCode,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternMissingPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternMissingPrefixDraft.admitted_intern_missing_search_uniform_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternOrderedPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternMatchedPrefixDraft FirmwareAdmittedInternRejectedSetupDraft

/- NONIMPORT exact genuine parents: matching123 r1634a / rejected125 r1636a / PrefixAppend.
The memory-derived first-mismatch cursor is selected before quantifying current machine states,
exactly as original InternOrderedSearch; no recursive successful-machine premise is added. -/
private theorem ordered_search_input {base current : State} {scratch : Nat} {token : List Byte}
    (frame : InternSearchFrame base current)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (zero : readByteReg base .bh = 0) :
    loadWord current .ss (current.regs .sp) = BitVec.ofNat 16 scratch ∧
      current.regs .bp = BitVec.ofNat 16 (token.length+1) ∧
      current.segments .es = current.segments .ds ∧ current.flags.direction = false ∧ readByteReg current .bh = 0 := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(frame.registers .bp (by decide) (by decide) (by decide) (by decide)).trans count,
    ?_,frame.direction.trans forward,?_⟩
  · simpa [loadWord,stack,frame.memory,frame.segments] using saved
  · rw [frame.segments]
    exact es
  · unfold readByteReg
    simp only [byteRegWord]
    rw [frame.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact zero

theorem admitted_intern_ordered_search_uniform_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {base : State} {world : BiosWorld} {ceiling scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (found : firstInitialName token records=some result)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (count : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (upper : (base.regs .sp).toNat+3<32768) (bounded : (base.regs .sp).toNat+2≤ceiling) :
    ∃ steps : Nat, ∀ current : State, InternSearchFrame base current → current.ip=197 →
      current.regs .di=BitVec.ofNat 16 start → Compatible current world →
      ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        steps current out world world [] ∧ RuntimeCodeLoaded out ∧
        InternCandidateMatchedPost base out scratch result ∧ Compatible out world := by
  revert scan found
  induction records generalizing start with
  | nil =>
    intro scan found
    simp [firstInitialName] at found
  | cons head rest ih =>
    intro scan found
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      subst name
      refine ⟨10,?_⟩
      intro current frame entry destination initial
      have input := ordered_search_input frame saved count es forward zero
      have currentSp : current.regs .sp=base.regs .sp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have currentUpper : (current.regs .sp).toNat+3<32768 := by rw [currentSp]; exact upper
      have currentBound : (current.regs .sp).toNat+2≤ceiling := by rw [currentSp]; exact bounded
      obtain ⟨out,actualPrefix,finalCode,post,compatible⟩ := admitted_intern_matching_candidate_ten_prefix transport
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2
        input.1 (by rw [parsed.1]; exact destination) input.2.1 input.2.2.1 input.2.2.2.1
        (intern_search_code code frame) entry input.2.2.2.2 currentUpper currentBound initial
      exact ⟨out,actualPrefix,finalCode,by simpa only [chosen] using intern_search_matched_post frame post,compatible⟩
    · have later : firstInitialName token rest=some result := by simpa only [firstInitialName,if_neg equal] using found
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      obtain ⟨tailSteps,tailMachine⟩ := ih tailScan later
      let byteInput := setReg (setReg base .si (BitVec.ofNat 16 scratch)) .di (BitVec.ofNat 16 offset)
      have source : byteInput.regs .si = BitVec.ofNat 16 scratch := by simp [byteInput,setReg]
      have destination : byteInput.regs .di = BitVec.ofNat 16 offset := by simp [byteInput,setReg]
      have inputEs : byteInput.segments .es = byteInput.segments .ds := es
      have inputToken : ScratchTokenRep byteInput scratch token :=
        ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
      have inputName : SymbolName byteInput offset name :=
        ⟨represented.1.bound,represented.1.nonzero,represented.1.bytes,represented.1.terminator⟩
      obtain ⟨matchedBytes,inside,cursorBound,matching,different⟩ := intern_token_first_mismatch
        (st := byteInput) inputToken inputName source destination inputEs (Ne.symm equal)
      have prefixBytes : ∀ i, i < matchedBytes →
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+i))) =
            base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+i))) := by
        intro i bounded
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using matching i bounded
      have differentBytes : base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+matchedBytes))) ≠
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+matchedBytes))) := by
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using different
      let rejectedSteps := 11+2*(name.length-matchedBytes+1)
      refine ⟨rejectedSteps+tailSteps,?_⟩
      intro current frame entry currentDestination initial
      have input := ordered_search_input frame saved count es forward zero
      have currentSp : current.regs .sp=base.regs .sp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have currentUpper : (current.regs .sp).toNat+3<32768 := by rw [currentSp]; exact upper
      have currentBound : (current.regs .sp).toNat+2≤ceiling := by rw [currentSp]; exact bounded
      obtain ⟨next,rejectPrefix,rejectCode,rejectPost,rejectCompatible⟩ := admitted_intern_rejected_candidate_prefix transport
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2 inside cursorBound
        (by intro i bound; simpa only [frame.memory,frame.segments] using prefixBytes i bound)
        (by simpa only [frame.memory,frame.segments] using differentBytes)
        input.1 (by rw [parsed.1]; exact currentDestination) input.2.1 countBound input.2.2.1 input.2.2.2.1
        (intern_search_code code frame) entry input.2.2.2.2 false currentUpper currentBound initial
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨out,tailPrefix,finalCode,post,compatible⟩ :=
        tailMachine next nextFrame rejectPost.entry nextDestination rejectCompatible
      exact ⟨out,by simpa only [List.nil_append] using rejectPrefix.append_prefix tailPrefix,finalCode,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternOrderedPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternOrderedPrefixDraft.admitted_intern_ordered_search_uniform_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternNewNameLoopDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternMissingPrefixDraft FirmwareAdmittedInternNewNameCopyDraft

/- NONIMPORT: missingUniform108 r1641a + actualNewCopy52 r1642a + public PrefixAppend.
These are the original InternNewNameLoop resources, including its derived next-empty byte. -/
theorem admitted_intern_new_name_loop_uniform_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {ceiling scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (missing : firstInitialName token records=none)
    (nonempty : token≠[]) (scratchWord : before.regs .cx=BitVec.ofNat 16 scratch)
    (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (count : before.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (es : before.segments .es=0x7c0)
    (forward : before.flags.direction=false) (zero : readByteReg before .bh=0)
    (sourceEnd : scratch+token.length+1<65536) (destinationEnd : finish+token.length+1<32768)
    (codeSeparate : 471≤finish) (tokenSeparate : finish+token.length+1≤scratch)
    (stackSeparate : finish+token.length+1≤(before.regs .sp).toNat)
    (stackBound : (before.regs .sp).toNat+3<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<finish)
    (empty : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0)
    (bounded : (before.regs .sp).toNat+2≤ceiling) :
    ∃ searchSteps : Nat, ∀ current : State, InternSearchFrame before current → current.ip=197 →
      current.regs .di=0 → Compatible current world →
      ∃ out, AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        (searchSteps+3) current out world world [] ∧
        InternNewNamePost semantic before out scratch finish token records ∧ Compatible out world := by
  have esDs : before.segments .es=before.segments .ds := es.trans rep.heap.ds.symm
  obtain ⟨searchSteps,searchMachine⟩ := admitted_intern_missing_search_uniform_prefix transport tokenRep scanRep
    missing saved count countBound esDs forward code zero stackBound bounded
  refine ⟨searchSteps,?_⟩
  intro current frame entry destination initial
  obtain ⟨copyState,searchPrefix,copyCode,copyEntry,copyCompatible⟩ :=
    searchMachine current frame entry destination initial
  obtain ⟨returnPrefix,post,compatible⟩ := admitted_intern_new_name_copy_three_prefix transport rep tokenRep
    scanRep missing nonempty scratchWord copyEntry code cs ss es forward sourceEnd destinationEnd codeSeparate
    tokenSeparate stackSeparate stackBound fields empty bounded copyCompatible
  exact ⟨internCopyReturn copyState,by simpa only [List.nil_append] using searchPrefix.append_prefix returnPrefix,
    post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternNewNameLoopDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternNewNameLoopDraft.admitted_intern_new_name_loop_uniform_prefix


namespace SectorLisp.X86.FirmwareAdmittedInternReaderNatForwardDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternEntryPrefixDraft FirmwareAdmittedInternOrderedPrefixDraft FirmwareAdmittedInternNewNameLoopDraft

/- NONIMPORT current genuine5 r1645a / ordered115 r1637a / missingLoop46 r1643a /
original InternReaderSpareBytes + ContextualFirmware/TraceCut/PrefixAppend.
All original Intern-reader inputs are retained. Only AFTER constructing SAMEUntil,
its forward erasure calibrates full original post and inclusive remaining spare. -/
theorem admitted_intern_reader_spare_nat_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish limit : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (spare : ReaderSpareBytes before finish limit) (separate : limit<(before.regs .sp).toNat-2)
    (within : (internName token records finish).finish≤limit)
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (nonempty : token≠[])
    (scratchStart : (before.regs .cx).toNat=scratch) (scratchFinish : (before.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded before) (entry : before.ip=189)
    (es : before.segments .es=0x7c0) (forward : before.flags.direction=false)
    (zero : readByteReg before .bh=0) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(before.regs .sp).toNat-2 ∨ (before.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(before.regs .sp).toNat-2)
    (appendResources : firstInitialName token records=none → InternAppendResources semantic before scratch finish token)
    (initial : Compatible before world) :
    ∃ count out, AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat) count before out world world [] ∧
      InternProcedurePost semantic before out scratch finish token records ∧
      ReaderSpareBytes out (internName token records finish).finish limit ∧ Compatible out world := by
  obtain ⟨entryPrefix,saved,prepPost,prepCode,preparedStack,preparedNat,preparedCompatible⟩ :=
    admitted_intern_entry_five_prefix transport rep tokenRep scanRep scratchStart scratchFinish countBound code entry
      cs ss lower upper atomicBelow tokenSeparate tableSeparate false (Nat.le_refl ((before.regs .sp).toNat)) initial
  let prepared := internPreparation4 false (internSave before)
  have originalScratch : before.regs .cx=BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .cx).isLt
    simp only [BitVec.toNat_ofNat,scratchStart]
    omega
  have preparedCx : prepared.regs .cx=before.regs .cx :=
    (prepPost.raw.registers .cx (by decide) (by decide)).trans (saved.registers .cx (by decide))
  have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
    rw [prepPost.raw.registers .sp (by decide) (by decide)]
    exact prepPost.savedWord.trans saved.savedPointer
  have preparedCount : prepared.regs .bp=BitVec.ofNat 16 (token.length+1) := by
    apply BitVec.eq_of_toNat_eq
    have countNat : (prepared.regs .bp).toNat=token.length+1 := prepPost.count
    rw [countNat]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]
  have preparedSegments : prepared.segments=before.segments := prepPost.raw.segments.trans saved.segments
  have preparedForward : prepared.flags.direction=false :=
    prepPost.raw.direction.trans ((congrArg (fun flags => flags.direction) saved.flags).trans forward)
  have preparedZero : readByteReg prepared .bh=0 := by
    unfold readByteReg
    simp only [byteRegWord]
    rw [prepPost.raw.registers .bx (by decide) (by decide),saved.registers .bx (by decide)]
    exact zero
  have preparedEs : prepared.segments .es=prepared.segments .ds := by rw [preparedSegments]; exact es.trans rep.heap.ds.symm
  have preparedUpper : (prepared.regs .sp).toNat+3<32768 := by rw [preparedNat]; omega
  have preparedBound : (prepared.regs .sp).toNat+2≤(before.regs .sp).toNat := by rw [preparedNat]; omega
  have outcome : ∃ n out, AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      n prepared out world world [] ∧ out.regs .sp=prepared.regs .sp+4 ∧ Compatible out world := by
    cases lookup : firstInitialName token records with
    | some symbol =>
      obtain ⟨n,uniform⟩ := admitted_intern_ordered_search_uniform_prefix transport prepPost.tokenRep prepPost.scanRep
        lookup preparedSaved preparedCount countBound preparedEs preparedForward prepCode preparedZero preparedUpper preparedBound
      obtain ⟨out,actualPrefix,finalCode,post,compatible⟩ := uniform prepared (intern_search_frame_refl prepared)
        prepPost.raw.entry prepPost.raw.candidateWord preparedCompatible
      exact ⟨n,out,actualPrefix,post.stack,compatible⟩
    | none =>
      have resources := appendResources lookup
      have preparedEmpty : prepared.memory
          (physical (prepared.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0 := by
        have point : (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat=
            31744+finish+token.length+1 := by
          rw [rep.heap.ds,physical_boot_toNat]
          simp only [BitVec.toNat_ofNat]
          have bound := resources.destinationEnd
          omega
        have byte := intern_save_byte_frame ss lower upper
          (p := physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))
          (Or.inl (by rw [point]; have bound := resources.stackSeparate; omega))
        rw [prepPost.raw.memory,preparedSegments]
        exact byte.trans resources.empty
      obtain ⟨n,uniform⟩ := admitted_intern_new_name_loop_uniform_prefix transport prepPost.representation prepPost.tokenRep
        prepPost.scanRep lookup nonempty (preparedCx.trans originalScratch) preparedSaved preparedCount countBound prepCode
        (by rw [preparedSegments]; exact cs) (by rw [preparedSegments]; exact ss)
        (by rw [preparedSegments]; exact es) preparedForward preparedZero resources.sourceEnd resources.destinationEnd
        resources.codeSeparate resources.tokenSeparate (by rw [preparedNat]; have bound := resources.stackSeparate; omega)
        preparedUpper resources.fields preparedEmpty preparedBound
      obtain ⟨out,actualPrefix,post,compatible⟩ := uniform prepared (intern_search_frame_refl prepared)
        prepPost.raw.entry prepPost.raw.candidateWord preparedCompatible
      exact ⟨n+3,out,actualPrefix,post.stack,compatible⟩
  obtain ⟨n,out,tailPrefix,outStack,compatible⟩ := outcome
  have actualPrefix : AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      (5+n) before out world world [] := by
    simpa only [List.nil_append] using entryPrefix.append_prefix tailPrefix
  have outNat : (out.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [outStack,BitVec.toNat_add,show (4 : Word).toNat=4 from by decide]
    rw [preparedNat]
    have small : (before.regs .sp).toNat-2+4<65536 := by omega
    rw [Nat.mod_eq_of_lt small]
    omega
  have stopped : (before.regs .sp).toNat<(out.regs .sp).toNat := by rw [outNat]; omega
  have natUntil : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      (5+n) before out world world [] := by
    simpa only [Nat.add_zero,List.append_nil] using actualPrefix.append_until (AdmittedBiosUntil.done stopped)
  have endpoint : internCallerBoundary before out := by
    change out.regs .sp=before.regs .sp+2
    apply BitVec.eq_of_toNat_eq
    rw [outNat,BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have included : ∀ st, internCallerBoundary before st → (before.regs .sp).toNat<(st.regs .sp).toNat := by
    intro st hit
    change st.regs .sp=before.regs .sp+2 at hit
    rw [hit,BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    rw [Nat.mod_eq_of_lt (show (before.regs .sp).toNat+2<65536 from by omega)]
    omega
  have actualUntil : AdmittedBiosUntil Protected (internCallerBoundary before) (5+n) before out world world [] :=
    admitted_until_retarget natUntil included endpoint
  obtain ⟨post,worldSame,eventSame,preserved⟩ := intern_reader_spare_caller_return spare separate within rep tokenRep scanRep
    nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow
    tokenSeparate tableSeparate appendResources (admitted_until_erases actualUntil)
  exact ⟨5+n,out,natUntil,post,preserved,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternReaderNatForwardDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternReaderNatForwardDraft.admitted_intern_reader_spare_nat_first_return


namespace SectorLisp.X86.FirmwareAdmittedInternReaderNatResourceDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternReaderNatForwardDraft

/- NONIMPORT: genuine Intern189126 r1646a + original InternReaderSpareExecution pure resources/post.
The original resource derivation is unchanged; only its execution provider is genuine SAME.
Allowance, capacity, inclusive spare, semantic internName and whole ReaderProcedurePost are retained. -/
theorem admitted_intern_reader_spare_resource_nat_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) (initial : Compatible st world) :
    ∃ (count : Nat) (out : State), AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world world [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out world
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit ∧ Compatible out world := by
  have localRoom : 16≤budget := allowance
  have room := resources.stackRoom
  have names := AssemblyReader.reader_name_frame_intern reader token
  have table := resources.table
  have initialTable : reader.finish<(st.regs .sp).toNat-2 := by have monotone := names.1; omega
  have atomicBelow : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  have start : (st.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [rep.evaluation.heap.frontier,encodeCell_toNat rep.evaluation.heap.capacity]
  have countBound : token.length+1<65536 := by omega
  have appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval st (32768+4*reader.eval.data.next) reader.finish token := by
    intro missing
    have appendWithin : reader.finish+token.length+1≤limit := by simpa only [intern_name_new missing] using within
    exact reader_append_resources_of_budget missing resources allowance sourceRoom
      (reader_append_memory_of_spare spare appendWithin codeSeparate fieldsFrontier)
  obtain ⟨count,out,run,post,preserved,compatible⟩ := admitted_intern_reader_spare_nat_first_return transport (world := world) spare separate within
    rep.evaluation tokenRep rep.symbols nonempty start destination countBound code entry es forward zero cs ss
    (by omega) resources.stackUpper atomicBelow (Or.inr (by have upper := resources.stackUpper; omega))
    initialTable appendResources initial
  exact ⟨count,out,run,intern_reader_post rep start destination countBound post,preserved,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternReaderNatResourceDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternReaderNatResourceDraft.admitted_intern_reader_spare_resource_nat_first_return


namespace SectorLisp.X86.FirmwareAdmittedReadAtomNatResourceDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReadDispatchDraft FirmwareAdmittedInternReaderNatResourceDraft

/- NONIMPORT exact genuineDispatch53 r1612a / InternReaderResource54 r1647a /
original GetObjectAtomSpareExecution pure frames and resources. All initial stage inputs retained. -/
theorem admitted_get_object_atom_spare_resource_nat_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {st : State} {world : BiosWorld}
    {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg st .al=40 ↔ token=[40]) (notOpening : token≠[40])
    (code : RuntimeCodeLoaded st) (entry : st.ip=185) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) (initial : Compatible st world) :
    ∃ (count : Nat) (out : State), AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world world [] ∧
      AssemblyReader.ReadObject context token reader (AssemblyReader.internState reader token)
        (.atom (internName token reader.records reader.finish).symbol) [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out world
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit ∧ Compatible out world := by
  obtain ⟨dispatchPrefix,dispatchCode,frame,dispatchCompatible⟩ :=
    admitted_read_dispatch_two_prefix transport code entry (Nat.le_refl _) initial
  have notByte : ¬readByteReg st .al=BitVec.ofNat 8 40 := fun actual => notOpening (classification.mp actual)
  have internEntry : (getObjectDispatch st).ip=189 := by simpa only [if_neg notByte] using frame.entry
  have actualResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      ((getObjectDispatch st).regs .sp).toNat budget := by simpa only [frame.registers] using resources
  have actualRep : AssemblyReaderRep reader (getObjectDispatch st) world :=
    ⟨get_object_dispatch_eval_memory rep.evaluation frame,get_object_symbol_scan rep.symbols frame,
      by simpa only [readByteReg,frame.registers] using rep.pending,rep.environment⟩
  have actualDestination : ((getObjectDispatch st).regs .di).toNat=32768+4*reader.eval.data.next+token.length := by
    simpa only [frame.registers] using destination
  have actualZero : readByteReg (getObjectDispatch st) .bh=0 := by
    simpa only [readByteReg,frame.registers] using zero
  obtain ⟨count,out,run,post,preserved,compatible⟩ := admitted_intern_reader_spare_resource_nat_first_return transport actualResources allowance
    (get_object_dispatch_spare_bytes spare frame) (by simpa only [frame.registers] using separate) within sourceRoom
    codeSeparate fieldsFrontier actualRep (get_object_token_rep tokenRep frame) nonempty actualDestination
    dispatchCode internEntry (by simpa only [frame.segments] using es) (frame.direction.trans forward) actualZero
    (by simpa only [frame.segments] using cs) (by simpa only [frame.segments] using ss) dispatchCompatible
  have sameBoundary : (fun current : State => ((getObjectDispatch st).regs .sp).toNat<(current.regs .sp).toNat)=
      (fun current : State => (st.regs .sp).toNat<(current.regs .sp).toNat) := by
    funext current
    rw [congrFun frame.registers .sp]
  rw [sameBoundary] at run
  have whole : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      (2+count) st out world world [] := by
    simpa only [List.nil_append] using dispatchPrefix.append_until run
  exact ⟨2+count,out,whole,AssemblyReader.ReadObject.atom notOpening nonempty,
    get_object_dispatch_reader_post frame post,preserved,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReadAtomNatResourceDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReadAtomNatResourceDraft.admitted_get_object_atom_spare_resource_nat_first_return


namespace SectorLisp.X86.FirmwareAdmittedTokenEchoAvailableLowerDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenEchoCallDraft FirmwareAdmittedTokenEchoPostDraft
open FirmwareAdmittedTeletypeAvailabilityDraft FirmwareAdmittedCharacterAvailableDraft
open FirmwareAdmittedTokenEchoLowerPostDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts: EchoCall58, pureEchoPost100,
root genuineCharacter61/video64, AdmittedChildPrefixKernelCheck and PrefixAppend.
The actual character Until is constructed from independent video availability,
then retained as a nonstopping parent chunk. No successful echo is an input. -/
theorem admitted_token_echo_available_full_lower_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (availability : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count out after,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        (2+count) before out world after
        ((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩ (readByteReg before .al)).map BiosEvent.teletype) ∧
      GetTokenEchoPost semantic before out scratch token records finish ∧
      after.keys=world.keys ∧
      after.teletype=world.teletype++characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩ (readByteReg before .al) ∧
      (∀ point : Address, TokenLowerProtected before point → out.memory point=before.memory point) ∧
      Compatible out after := by
  obtain ⟨callPrefix,calledHeap,calledCode,calledIp,saved,cache,calledSp,layout,calledCompatible⟩ :=
    admitted_token_echo_call_two_prefix transport rep.heap code entry cs ss lower upper bounded initial
  have registers := get_token_echo_registers before
  have calledCs := (congrFun registers.2.2.2.1 .cs).trans cs
  let context : PrintContext := ⟨readByteReg before .bh,readByteReg before .bl⟩
  have calledBx : (getTokenEchoCall before).regs .bx=before.regs .bx := registers.2.2.1 .bx (by decide) (by decide)
  have contextRep : PrintContextRep context (getTokenEchoCall before) := by
    constructor <;> simp only [context,readByteReg,byteRegWord,byteRegHigh,calledBx]
  obtain ⟨count,out,after,actualCharacter,characterPost,characterArch,characterBios,eventModel,compatible⟩ :=
    admitted_print_character_available_first_return transport availability calledCode calledIp layout calledCs contextRep calledCompatible
  have included : ∀ st : State, ceiling<(st.regs .sp).toNat →
      ((getTokenEchoCall before).regs .sp).toNat<(st.regs .sp).toNat := by
    intro st stopped
    rw [calledSp]
    omega
  have characterPrefix := admitted_child_until_parent_prefix included actualCharacter
  have fullPost := token_echo_full_post_of_actual_character rep prefixRep scan high code entry cs ss lower upper
    fields tableSeparate characterPost
  have calledAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have whole := callPrefix.append_prefix characterPrefix
  rw [calledAl] at whole
  have output := characterPost.teletype
  rw [calledAl] at output
  exact ⟨count,out,after,by simpa only [context,List.nil_append] using whole,
    fullPost,characterPost.queue,by simpa only [context] using output,
    fun point protection => token_echo_lower_frame_of_actual_character_post
      entry ss lower upper characterPost protection,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenEchoAvailableLowerDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoAvailableLowerDraft.admitted_token_echo_available_full_lower_prefix


namespace SectorLisp.X86.FirmwareAdmittedReadAtomNatWholeDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReadAtomNatResourceDraft

/- NONIMPORT / SOURCE_ONLY: exact parent atom185 resource79 and original GetObjectAtomWholeResources.
All original ObjectStack/whole-resource hypotheses and pure semantic transports are retained. -/
theorem admitted_get_object_atom_whole_resource_nat_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {context : AssemblyReader.ReaderContext}
    {reader output : AssemblyReader.ReaderState} {st : State} {world : BiosWorld}
    {token : List Byte} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ObjectStack context token reader output value events budget)
    (notOpening : token≠[40])
    (whole : AssemblyReader.ReaderWholeResources reader output (st.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes st reader.finish limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg st .al=40 ↔ token=[40])
    (code : RuntimeCodeLoaded st) (entry : st.ip=185) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) (initial : Compatible st world) :
    ∃ (count : Nat) (out : State), AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world world events ∧
      ReaderProcedurePost reader output st out world value ∧ ReaderSpareBytes out output.finish limit ∧ Compatible out world := by
  have nonempty : token≠[] := by
    cases certificate with
    | atom different nonempty => exact nonempty
    | list child => exact False.elim (notOpening rfl)
  obtain ⟨outputSame,valueSame,eventSame⟩ := AssemblyReader.read_object_atom_exact notOpening
    (AssemblyReader.object_stack_semantics certificate)
  have allowance := AssemblyReader.object_stack_local certificate
  have localRoom : 16≤budget := allowance
  have resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      (st.regs .sp).toNat budget := by rw [←outputSame]; exact whole.resources
  have within : (internName token reader.records reader.finish).finish≤limit := by
    have bound := whole.names.within
    rw [outputSame] at bound
    exact bound
  have separate : limit<(st.regs .sp).toNat-2 := by have bound := whole.names.limitFloor; omega
  obtain ⟨count,out,run,semantic,post,preserved,compatible⟩ := admitted_get_object_atom_spare_resource_nat_first_return (context := context) transport
    resources allowance spare separate within sourceRoom whole.names.codeLower whole.names.fieldsBefore
    rep tokenRep nonempty destination classification notOpening code entry es forward zero cs ss initial
  rw [←eventSame] at run
  rw [←outputSame,←valueSame] at post
  rw [←outputSame] at preserved
  exact ⟨count,out,run,post,preserved,compatible⟩


end SectorLisp.X86.FirmwareAdmittedReadAtomNatWholeDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReadAtomNatWholeDraft.admitted_get_object_atom_whole_resource_nat_first_return


namespace SectorLisp.X86.FirmwareAdmittedTokenIterationAvailableEventsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedTokenKeyboardSupplyDraft FirmwareAdmittedTokenEchoAvailableLowerDraft
open FirmwareAdmittedTokenDecisionPrefixDraft FirmwareAdmittedTokenIterationPostDraft

/- NONIMPORT / SOURCE_ONLY. Exact parents are Supply51, fullEcho63,
decision58 and pureIteration75. No completed token/echo/keyboard path is an
input: the two restricted independent firmware profiles construct those paths. -/
theorem admitted_token_iteration_available_events_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish allowance ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (keys : world.keys≠[])
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count out key after requests,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        count before out world after (.keyboard key::requests.map BiosEvent.teletype) ∧
      GetTokenIterationPost semantic before out key world after scratch token records finish ∧
      after.teletype=world.teletype++requests ∧
      (∀ point : Address, TokenLowerProtected before point → out.memory point=before.memory point) ∧
      (.keyboard key::requests.map BiosEvent.teletype)=AssemblyReader.keyEvents (tokenReaderContext before) key ∧
      Compatible out after := by
  obtain ⟨witness,front,frontPost,keyPost,keyCompatible⟩ :=
    admitted_token_ready_available_keyboard_prefix transport keyboardAvailable ready entry auxiliary keys bounded initial
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    frontPost.registers .sp (by decide) (by decide) (by decide)
  have layout : InterruptLayout (tokenLoopPrefixState auxiliary before) :=
    ⟨(congrFun frontPost.segments .ss).trans ready.ss,by rw [middleSp]; have h:=ready.lower; omega,
      by rw [middleSp]; exact ready.upper⟩
  have keyRep := get_token_keyboard_eval_memory frontPost.represented layout keyPost
    (by intro symbol car cdr defined; rw [middleSp]; have h:=ready.atomicSeparate symbol car cdr defined; omega)
  have keyPrefix := get_token_keyboard_prefix frontPost.prefix layout keyPost
    frontPost.represented.heap.ds ready.scratchHigh
  have keyScan := get_token_keyboard_symbol_scan frontPost.symbols layout keyPost
    frontPost.represented.heap.ds (by rw [middleSp]; have h:=ready.tableSeparate; omega)
  have keyCode := get_token_keyboard_code layout keyPost
    (get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
      (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss auxiliary world).2.2.1
    ((congrFun frontPost.segments .cs).trans ready.cs)
  have keySp : (iretData witness.exited).regs .sp=before.regs .sp := keyPost.stack.trans middleSp
  have keyBound : ((iretData witness.exited).regs .sp).toNat≤ceiling := by rw [keySp]; exact bounded
  obtain ⟨echoCount,echoed,after,echoPrefix,echoPost,queue,teletype,echoFrame,echoCompatible⟩ :=
    admitted_token_echo_available_full_lower_prefix transport videoAvailable keyRep keyPrefix keyScan ready.scratchHigh
      keyCode keyPost.entry ((congrFun keyPost.segments .cs).trans ((congrFun frontPost.segments .cs).trans ready.cs))
      ((congrFun keyPost.segments .ss).trans ((congrFun frontPost.segments .ss).trans ready.ss))
      (by rw [keySp]; exact ready.lower) (by rw [keySp]; exact ready.upper)
      (by intro symbol car cdr defined; rw [keySp]; exact ready.atomicSeparate symbol car cdr defined)
      (by rw [keySp]; exact ready.tableSeparate) keyBound keyCompatible
  have echoBound : (echoed.regs .sp).toNat≤ceiling := by rw [echoPost.stack]; exact keyBound
  obtain ⟨last,lastCode,lastPost,lastCompatible⟩ :=
    admitted_token_decision_full_prefix transport echoPost.code echoPost.entry echoBound echoCompatible
  have actualPrefix := (front.append_prefix echoPrefix).append_prefix last
  have fullPost := token_iteration_post_of_actual_parts frontPost layout keyPost echoPost queue lastPost lastCode
  let requests := characterRequests
    ⟨readByteReg (iretData witness.exited) .bh,readByteReg (iretData witness.exited) .bl⟩
    (readByteReg (iretData witness.exited) .al)
  have output : after.teletype=world.teletype++requests := by
    rw [teletype,keyPost.teletype]
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (tokenDecisionState echoed).memory point=before.memory point := by
    intro point protection
    have middleProtection : TokenLowerProtected (tokenLoopPrefixState auxiliary before) point := by
      unfold TokenLowerProtected
      rw [middleSp]
      exact protection
    have keyProtection : TokenLowerProtected (iretData witness.exited) point := by
      unfold TokenLowerProtected
      rw [keySp]
      exact protection
    rw [lastPost.memory]
    exact (echoFrame point keyProtection).trans
      ((get_token_keyboard_lower_frame keyPost middleProtection).trans
        (get_token_loop_lower_frame ready entry auxiliary world protection))
  have keyedBx : (iretData witness.exited).regs .bx=before.regs .bx :=
    (keyPost.registers .bx (by decide)).trans (frontPost.registers .bx (by decide) (by decide) (by decide))
  have canonicalRequests : requests=AssemblyReader.keyRequests (tokenReaderContext before) witness.key := by
    dsimp only [requests]
    rw [get_token_keyboard_ascii keyPost]
    simp only [characterRequests,AssemblyReader.keyRequests,tokenReaderContext,
      readByteReg,byteRegWord,byteRegHigh,keyedBx]
    by_cases cr : witness.key.ascii=BitVec.ofNat 8 13 <;> simp [cr]
  have canonicalEvents : (.keyboard witness.key::requests.map BiosEvent.teletype)=
      AssemblyReader.keyEvents (tokenReaderContext before) witness.key := by
    rw [AssemblyReader.keyEvents,canonicalRequests]
  refine ⟨tokenLoopPrefixCount (readByteReg before .dl)+(witness.firmwareCount+2)+
      (2+echoCount)+tokenDecisionCount (readByteReg echoed .al),
      tokenDecisionState echoed,witness.key,after,requests,?_,fullPost,output,lowFrame,canonicalEvents,lastCompatible⟩
  · simpa only [requests,List.cons_append,List.nil_append,List.append_nil] using actualPrefix

end SectorLisp.X86.FirmwareAdmittedTokenIterationAvailableEventsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenIterationAvailableEventsDraft.admitted_token_iteration_available_events_prefix


namespace SectorLisp.X86.FirmwareAdmittedTokenFiniteScanEventsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedTokenIterationAvailableEventsDraft

/- NONIMPORT / SOURCE_ONLY. Exact parents: availableIteration68,
GetTokenScanForward and PrefixAppend. Recursion decreases the actual key list;
only pure scanToken success, original RAM resources and independent firmware
profiles are inputs. No machine run or completed reader is assumed. -/
theorem admitted_token_finite_scan_prefix_saved_events
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish ceiling : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {keys : List BiosKey} {result : TokenScanResult}
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88)
    (observed : scanToken (readByteReg before .dl) token keys=some result)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count out after events,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        count before out world after events ∧
      GetTokenScanPost semantic before out after scratch records finish result ∧
      (∃ front, result.token=front++[tokenSavedByte out]) ∧ 32<(tokenSavedByte out).toNat ∧
      (∀ point : Address, TokenLowerProtected before point → out.memory point=before.memory point) ∧
      events=(keys.take result.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      Compatible out after := by
  induction keys generalizing semantic before world token result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    have available : world.keys≠[] := by rw [input]; simp
    obtain ⟨iterationCount,middle,processedKey,middleWorld,requests,iteration,post,output,iterationFrame,iterationEvents,middleCompatible⟩ :=
      admitted_token_iteration_available_events_prefix transport keyboardAvailable videoAvailable
        ready entry false available bounded initial
    have heads : key::rest=processedKey::middleWorld.keys := input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : processedKey=key := equal.1.symm
    have afterInput : middleWorld.keys=rest := equal.2.symm
    rw [keySame] at post iterationEvents iteration
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    have nextBound : (middle.regs .sp).toNat≤ceiling := by rw [post.stack]; exact bounded
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more (readByteReg before .dl) token key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte (readByteReg before .dl) token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        have nextEntry : middle.ip=88 := post.entry.trans keepScanning
        have nextObserved : scanToken (readByteReg middle .dl)
            (appendTokenByte (readByteReg before .dl) token) rest=some next := by
          rw [post.newCharacter]
          exact tail
        obtain ⟨tailCount,out,after,tailEvents,tailPrefix,tailPost,tailSaved,tailNonspace,tailFrame,tailTrace,compatible⟩ :=
          ih (semantic := keyboardEchoState semantic key) (before := middle) (world := middleWorld)
            (token := appendTokenByte (readByteReg before .dl) token) (result := next)
            nextReady afterInput nextEntry nextObserved nextBound middleCompatible
        have actualPrefix := iteration.append_prefix tailPrefix
        have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat →
            offset.toNat+1<32768 → loadWord out .ss offset=loadWord before .ss offset := by
          intro offset above bound
          have middleAbove : (middle.regs .sp).toNat≤offset.toNat := by rw [post.stack]; exact above
          exact (tailPost.caller offset middleAbove bound).trans (post.caller offset above bound)
        have finalPost : GetTokenScanPost semantic before out after scratch records finish
            {next with consumed := next.consumed+1} :=
          ⟨tailPost.entry,tailPost.ready,tailPost.pending,tailPost.cache,tailPost.remaining,
            tailPost.stack.trans post.stack,tailPost.segments.trans post.segments,
            tailPost.direction.trans post.direction,tailPost.interrupt.trans post.interrupt,
            tailPost.trap.trans post.trap,caller,by
              intro reg notAx notDx notSp notBp notSi notDi
              exact (tailPost.registers reg notAx notDx notSp notBp notSi notDi).trans
                (post.registers reg notAx notDx notSp notBp notSi notDi)⟩
        have finalFrame : ∀ point : Address, TokenLowerProtected before point →
            out.memory point=before.memory point := by
          intro point protection
          have middleProtection : TokenLowerProtected middle point := by
            unfold TokenLowerProtected
            rw [post.stack]
            exact protection
          exact (tailFrame point middleProtection).trans (iterationFrame point protection)
        have currentContext := get_token_iteration_context post
        have finalTrace : ((.keyboard key::requests.map BiosEvent.teletype)++tailEvents)=
            ((key::rest).take (next.consumed+1)).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) := by
          rw [tailTrace,currentContext,iterationEvents]
          rfl
        exact ⟨_,out,after,_,actualPrefix,finalPost,tailSaved,tailNonspace,finalFrame,finalTrace,compatible⟩
    · rw [scan_token_stop (readByteReg before .dl) token key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      have finalReady : TokenLoopReady (keyboardEchoState semantic key) middle scratch
          (appendTokenByte (readByteReg before .dl) token) records finish middleWorld.keys.length := by
        rw [afterInput]
        exact nextReady
      have finalPost : GetTokenScanPost semantic before middle middleWorld scratch records finish
          ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,rest,1⟩ :=
        ⟨post.entry.trans (token_decision_stop_target keepScanning),finalReady,post.newCharacter,
          post.cache,afterInput,post.stack,post.segments,post.direction,post.interrupt,post.trap,post.caller,post.registers⟩
      have saved := get_token_iteration_saved_tail post keepScanning
      have finalTrace : (.keyboard key::requests.map BiosEvent.teletype)=
          ((key::rest).take 1).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) := by
        change (.keyboard key::requests.map BiosEvent.teletype)=AssemblyReader.keyEvents (tokenReaderContext before) key++[]
        simpa only [List.append_nil] using iterationEvents
      exact ⟨iterationCount,middle,middleWorld,_,iteration,finalPost,⟨token,saved.1⟩,saved.2,iterationFrame,finalTrace,middleCompatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenFiniteScanEventsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenFiniteScanEventsDraft.admitted_token_finite_scan_prefix_saved_events


namespace SectorLisp.X86.FirmwareAdmittedTokenFiniteReturnEventsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedTokenFiniteScanEventsDraft FirmwareAdmittedTokenReturnDraft
open FirmwareAdmittedTokenReturnLowerPostDraft

/- NONIMPORT / SOURCE_ONLY. Exact hosts: finiteScan89, actualReturn77,
GetTokenScanFinish and TokenScanTailSemantics. BH0 is propagated from original
BX preservation, and the actual RET reads the original caller stack word. -/
theorem admitted_token_finite_scan_first_return_saved_events
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {keys : List BiosKey} {result : TokenScanResult}
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) token keys=some result)
    (initial : Compatible before world) :
    ∃ count stopped after events,
      AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
        (count+3) before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after scratch records finish result ∧
      ((getTokenReturn stopped).regs .sp).toNat=(before.regs .sp).toNat+2 ∧
      0<result.token.length ∧ keys[result.consumed-1]?=some result.cache ∧
      (∃ front, result.token=front++[readByteReg (getTokenReturn stopped) .al]) ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      events=(keys.take result.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      Compatible (getTokenReturn stopped) after := by
  obtain ⟨count,stopped,after,events,actualPrefix,scan,saved,nonspace,scanFrame,scanTrace,compatible⟩ :=
    admitted_token_finite_scan_prefix_saved_events transport keyboardAvailable videoAvailable
      ready input entry observed (Nat.le_refl _) initial
  have zeroStopped : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scan.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zero
  obtain ⟨returnPrefix,returnUntil,returnPost,returnSp,returnCompatible⟩ :=
    admitted_token_return_three_first_stop transport scan.ready.representation scan.ready.prefix
      scan.ready.destination zeroStopped scan.ready.code scan.entry scan.ready.cs scan.ready.ss
      scan.ready.heapSeparate scan.ready.upper compatible
  have suffix : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      3 stopped (getTokenReturn stopped) after after [] := by
    simpa only [scan.stack] using returnUntil
  have actualUntil := actualPrefix.append_until suffix
  have fullPost := (get_token_scan_finish_execution scan zeroStopped).2.2
  have fullFrame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have stopProtection : TokenLowerProtected stopped point := by
      unfold TokenLowerProtected
      rw [scan.stack]
      exact protection
    exact (token_return_original_low_frame scan.ready stopProtection).trans (scanFrame point protection)
  exact ⟨count,stopped,after,events,by simpa only [List.append_nil] using actualUntil,
    fullPost,by rw [returnSp,scan.stack],scan_token_nonempty observed,
    scan_token_last_key observed,get_token_return_saved_character fullPost saved,fullFrame,scanTrace,returnCompatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenFiniteReturnEventsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenFiniteReturnEventsDraft.admitted_token_finite_scan_first_return_saved_events


namespace SectorLisp.X86.FirmwareAdmittedGetListTokenReturnEventsCurrentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListTokenReadyCurrentDraft FirmwareAdmittedTokenFiniteReturnEventsDraft

/- NONIMPORT / SOURCE_ONLY. Host real GetListTokenCallerFrames and TokenScanDelimiter.
 Exact parents: Ready47, canonical finiteReturn64; event trace is derived, not assumed.

Child26, PrefixAppend, GetListTokenEntryResources/GetListTokenCallerFrames.
Only the CALL288/MOV86 CPU prefix is composed with the full finite scanner.
No first-keyboard chunk is inserted, so no keyboard service is duplicated. -/
theorem admitted_get_list_caller_finite_token_return_classified_events_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish ceiling : Nat} {result : TokenScanResult}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count stopped after events,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        (2+(count+3)) before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped (getTokenReturn stopped)
        after (32768+4*semantic.data.next) records finish result ∧
      (getTokenReturn stopped).ip=291 ∧ (getTokenReturn stopped).regs .sp=before.regs .sp ∧
      (∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache ∧
      (∃ front, result.token=front++[readByteReg (getTokenReturn stopped) .al]) ∧
      (readByteReg (getTokenReturn stopped) .al=41 ↔ result.token=[41]) ∧
      (∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
        point.toNat<31744+((before.regs .sp).toNat-10) →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      events=(world.keys.take result.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      Compatible (getTokenReturn stopped) after := by
  obtain ⟨front,ready,readyEntry,readySp,readyCompatible⟩ :=
    admitted_get_list_caller_token_ready_two_prefix transport rep scan code entry forward cs es ss lower upper
      fields tableSeparate zero room bounded initial
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have entered := (get_token_enter_execution prepared.code prepared.entry world).2.2.2.1
  have enteredSp : (getTokenEnter (getListTokenCall before)).regs .sp=(getListTokenCall before).regs .sp :=
    entered.registers .sp (by decide)
  have pending : readByteReg (getTokenEnter (getListTokenCall before)) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [entered.registers .dx (by decide),(get_list_token_call_registers before).2.1 .dx (by decide)]
  have contextEntered : tokenReaderContext (getTokenEnter (getListTokenCall before))=tokenReaderContext before := by
    unfold tokenReaderContext
    simp only [readByteReg,byteRegWord,byteRegHigh]
    rw [entered.registers .bx (by decide),(get_list_token_call_registers before).2.1 .bx (by decide)]
  have zeroEntered : readByteReg (getTokenEnter (getListTokenCall before)) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [entered.registers .bx (by decide)]
    exact prepared.zero
  have actualScan : scanToken (readByteReg (getTokenEnter (getListTokenCall before)) .dl) [] world.keys=some result := by
    rw [pending]
    exact observed
  obtain ⟨count,stopped,after,events,childUntil,post,returnSp,nonempty,lastKey,saved,childFrame,childTrace,compatible⟩ :=
    admitted_token_finite_scan_first_return_saved_events transport keyboardAvailable videoAvailable ready rfl readyEntry
      zeroEntered actualScan readyCompatible
  have included : ∀ st : State, ceiling<(st.regs .sp).toNat →
      ((getTokenEnter (getListTokenCall before)).regs .sp).toNat<(st.regs .sp).toNat := by
    intro st hit
    rw [readySp]
    omega
  have childPrefix := admitted_child_until_parent_prefix included childUntil
  have whole := front.append_prefix childPrefix
  have caller : ∀ offset : Word, ((getListTokenCall before).regs .sp).toNat≤offset.toNat →
      offset.toNat+1<32768 → loadWord (getTokenReturn stopped) .ss offset=loadWord (getListTokenCall before) .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter (getListTokenCall before)).regs .sp).toNat≤offset.toNat := by rw [enteredSp]; exact above
    exact (post.caller offset enteredAbove bound).trans (by simp only [loadWord,entered.memory,entered.segments])
  have calledPost : GetTokenScanReturnPost semantic (getListTokenCall before) stopped (getTokenReturn stopped)
      after (32768+4*semantic.data.next) records finish result :=
    ⟨post.representation,post.tokenRep,post.symbols,post.code,post.character,post.cache,post.pending,post.remaining,
      by rw [post.returned,enteredSp]; simp only [loadWord,entered.memory,entered.segments],
      by rw [post.stack,enteredSp],post.destination,post.segments.trans entered.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) entered.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) entered.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) entered.flags),caller,
      fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (entered.registers reg notDi)⟩
  have returnedIp : (getTokenReturn stopped).ip=291 := calledPost.returned.trans prepared.caller
  have returnedStack : (getTokenReturn stopped).regs .sp=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    rw [returnSp,readySp]
    omega
  have lowFrame : ∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
      point.toNat<31744+((before.regs .sp).toNat-10) →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point bootLow bootHigh below
    have childProtected : TokenLowerProtected (getTokenEnter (getListTokenCall before)) point := by
      refine ⟨bootLow,bootHigh,?_⟩
      rw [readySp]
      omega
    have enteredByte : (getTokenEnter (getListTokenCall before)).memory point=
        (getListTokenCall before).memory point := congrFun entered.memory point
    have calledByte : (getListTokenCall before).memory point=before.memory point :=
      get_list_token_call_byte_frame entry ss (by omega) upper (Or.inl (by omega))
    exact (childFrame point childProtected).trans (enteredByte.trans calledByte)
  exact ⟨count,stopped,after,events,by simpa only [List.nil_append] using whole,calledPost,returnedIp,returnedStack,
    fun offset above bound => get_list_token_return_caller_word calledPost entry ss lower upper above bound,
    nonempty,lastKey,saved,get_token_reader_delimiter (delimiter := 41) (by decide) observed saved,lowFrame,by simpa only [contextEntered] using childTrace,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListTokenReturnEventsCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTokenReturnEventsCurrentDraft.admitted_get_list_caller_finite_token_return_classified_events_prefix


namespace SectorLisp.X86.FirmwareAdmittedReadTokenReturnEventsDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReadTokenReadyDraft FirmwareAdmittedTokenFiniteReturnEventsDraft

/- NONIMPORT / SOURCE_ONLY. Exact parents: Ready47, canonical finiteReturn64,
Child26, PrefixAppend, GetObjectTokenEntryResources/GetObjectTokenCallerFrames.
Only the CALL182/MOV86 CPU prefix is composed with the full finite scanner.
No first-keyboard chunk is inserted, so no keyboard service is duplicated. -/
theorem admitted_read_caller_finite_token_return_classified_events_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {records : List (Nat × List Byte)} {finish ceiling : Nat} {result : TokenScanResult}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count stopped after events,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        (2+(count+3)) before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped (getTokenReturn stopped)
        after (32768+4*semantic.data.next) records finish result ∧
      (getTokenReturn stopped).ip=185 ∧ (getTokenReturn stopped).regs .sp=before.regs .sp ∧
      (∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache ∧
      (∃ front, result.token=front++[readByteReg (getTokenReturn stopped) .al]) ∧
      (readByteReg (getTokenReturn stopped) .al=40 ↔ result.token=[40]) ∧
      (∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
        point.toNat<31744+((before.regs .sp).toNat-10) →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      events=(world.keys.take result.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      Compatible (getTokenReturn stopped) after := by
  obtain ⟨front,ready,readyEntry,readySp,readyCompatible⟩ :=
    admitted_read_caller_token_ready_two_prefix transport rep scan code entry forward cs es ss lower upper
      fields tableSeparate zero room bounded initial
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have entered := (get_token_enter_execution prepared.code prepared.entry world).2.2.2.1
  have enteredSp : (getTokenEnter (getObjectTokenCall before)).regs .sp=(getObjectTokenCall before).regs .sp :=
    entered.registers .sp (by decide)
  have pending : readByteReg (getTokenEnter (getObjectTokenCall before)) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [entered.registers .dx (by decide),(get_object_token_call_registers before).2.1 .dx (by decide)]
  have contextEntered : tokenReaderContext (getTokenEnter (getObjectTokenCall before))=tokenReaderContext before := by
    unfold tokenReaderContext
    simp only [readByteReg,byteRegWord,byteRegHigh]
    rw [entered.registers .bx (by decide),(get_object_token_call_registers before).2.1 .bx (by decide)]
  have zeroEntered : readByteReg (getTokenEnter (getObjectTokenCall before)) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [entered.registers .bx (by decide)]
    exact prepared.zero
  have actualScan : scanToken (readByteReg (getTokenEnter (getObjectTokenCall before)) .dl) [] world.keys=some result := by
    rw [pending]
    exact observed
  obtain ⟨count,stopped,after,events,childUntil,post,returnSp,nonempty,lastKey,saved,childFrame,childTrace,compatible⟩ :=
    admitted_token_finite_scan_first_return_saved_events transport keyboardAvailable videoAvailable ready rfl readyEntry
      zeroEntered actualScan readyCompatible
  have included : ∀ st : State, ceiling<(st.regs .sp).toNat →
      ((getTokenEnter (getObjectTokenCall before)).regs .sp).toNat<(st.regs .sp).toNat := by
    intro st hit
    rw [readySp]
    omega
  have childPrefix := admitted_child_until_parent_prefix included childUntil
  have whole := front.append_prefix childPrefix
  have caller : ∀ offset : Word, ((getObjectTokenCall before).regs .sp).toNat≤offset.toNat →
      offset.toNat+1<32768 → loadWord (getTokenReturn stopped) .ss offset=loadWord (getObjectTokenCall before) .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter (getObjectTokenCall before)).regs .sp).toNat≤offset.toNat := by rw [enteredSp]; exact above
    exact (post.caller offset enteredAbove bound).trans (by simp only [loadWord,entered.memory,entered.segments])
  have calledPost : GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped (getTokenReturn stopped)
      after (32768+4*semantic.data.next) records finish result :=
    ⟨post.representation,post.tokenRep,post.symbols,post.code,post.character,post.cache,post.pending,post.remaining,
      by rw [post.returned,enteredSp]; simp only [loadWord,entered.memory,entered.segments],
      by rw [post.stack,enteredSp],post.destination,post.segments.trans entered.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) entered.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) entered.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) entered.flags),caller,
      fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (entered.registers reg notDi)⟩
  have returnedIp : (getTokenReturn stopped).ip=185 := calledPost.returned.trans prepared.caller
  have returnedStack : (getTokenReturn stopped).regs .sp=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    rw [returnSp,readySp]
    omega
  have lowFrame : ∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
      point.toNat<31744+((before.regs .sp).toNat-10) →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point bootLow bootHigh below
    have childProtected : TokenLowerProtected (getTokenEnter (getObjectTokenCall before)) point := by
      refine ⟨bootLow,bootHigh,?_⟩
      rw [readySp]
      omega
    have enteredByte : (getTokenEnter (getObjectTokenCall before)).memory point=
        (getObjectTokenCall before).memory point := congrFun entered.memory point
    have calledByte : (getObjectTokenCall before).memory point=before.memory point :=
      get_object_token_call_byte_frame entry ss (by omega) upper (Or.inl (by omega))
    exact (childFrame point childProtected).trans (enteredByte.trans calledByte)
  exact ⟨count,stopped,after,events,by simpa only [List.nil_append] using whole,calledPost,returnedIp,returnedStack,
    fun offset above bound => get_object_token_return_caller_word calledPost entry ss lower upper above bound,
    nonempty,lastKey,saved,get_token_reader_left_parenthesis observed saved,lowFrame,by simpa only [contextEntered] using childTrace,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReadTokenReturnEventsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenReturnEventsDraft.admitted_read_caller_finite_token_return_classified_events_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListReaderSparePrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListTokenReturnEventsCurrentDraft FirmwareAdmittedGetListDispatchCurrentDraft
open FirmwareAdmittedReaderWorldCurrentDraft FirmwareAdmittedReadTokenSparePostDraft

/- NONIMPORT / SOURCE_ONLY. Host current caller115/dispatch53/world44/spare36. Inclusive spare comes from original caller resources, never new post-scan empty RAM.
Construct actual admitted CALL/scan/return/dispatch first, then forward-project
that same prefix for world calibration. No Raw firmware assumptions or supply.
The original complete eleven-field GetListReaderPrefixPost remains unchanged. -/
theorem admitted_get_list_reader_full_spare_prefix {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    {ceiling : Nat} (bounded : (before.regs .sp).toNat≤ceiling)
    (initial : Compatible before world)
    {limit : Nat} (spare : ReaderSpareBytes before reader.finish limit)
    (spareFloor : limit<(before.regs .sp).toNat-10) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      ReaderSpareBytes middle reader.finish limit ∧ Compatible middle after := by
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,←rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,actual,tokenPost,returnedIp,returnedStack,callerWords,
      nonempty,lastKey,saved,classification,lowFrame,trace,compatible⟩ :=
    admitted_get_list_caller_finite_token_return_classified_events_prefix
      transport keyboardAvailable videoAvailable rep.evaluation rep.symbols code entry forward cs es ss
      lower upper fields tableSeparate zero room machineObserved bounded initial
  have canonicalTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    unfold AssemblyReader.scanEvents
    rw [rep.environment]
    exact trace
  have tokenBios := admitted_prefix_actual_bios actual
  have represented := assembly_reader_scan_return_original_world_rep rep observed tokenPost tokenBios canonicalTrace
  have returnBound : ((getTokenReturn stopped).regs .sp).toNat≤ceiling := by
    rw [returnedStack]
    exact bounded
  obtain ⟨dispatchPrefix,dispatchCode,frame,dispatchCompatible⟩ :=
    admitted_get_list_dispatch_two_prefix transport tokenPost.code returnedIp returnBound compatible
  have branch := get_list_token_dispatch_post tokenPost classification frame dispatchCode
  have whole : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      ((2+(count+3))+2) before (getListDispatch (getTokenReturn stopped)) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    simpa only [List.append_nil,canonicalTrace] using actual.append_prefix dispatchPrefix
  have middleRep : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getListDispatch (getTokenReturn stopped)) after :=
    ⟨get_list_dispatch_eval_memory represented.evaluation branch.frame,branch.symbols,branch.pending,represented.environment⟩
  have callRegs := get_list_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have unchanged : loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=
        loadWord (getTokenReturn stopped) .ss offset := by
      simp only [loadWord,branch.frame.memory,branch.frame.segments]
    exact unchanged.trans (callerWords offset above bound)
  have post : GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) after result :=
    ⟨middleRep,branch.code,branch.entry,branch.token,
      (congrFun branch.frame.registers .sp).trans returnedStack,
      branch.frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      branch.frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      branch.frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      branch.frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun branch.frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx),caller⟩
  have prefixSpare : ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit := by
    apply read_token_return_original_spare_bytes spare post.segments rep.evaluation.heap.ds spareFloor
    intro point bootLow bootHigh below
    exact (congrFun frame.memory point).trans (lowFrame point bootLow bootHigh below)
  have wholeBios := admitted_prefix_actual_bios whole
  exact ⟨_,_,after,whole,bios_execution_steps wholeBios,wholeBios,post,prefixSpare,dispatchCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListReaderSparePrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListReaderSparePrefixCurrentDraft.admitted_get_list_reader_full_spare_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListReaderRichPrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListTokenReturnEventsCurrentDraft FirmwareAdmittedGetListDispatchCurrentDraft
open FirmwareAdmittedReaderWorldCurrentDraft FirmwareAdmittedReadTokenSparePostDraft

/- NONIMPORT / SOURCE_ONLY. Host current caller115/dispatch53/world44/spare36. Inclusive spare comes from original caller resources, never new post-scan empty RAM.
Construct actual admitted CALL/scan/return/dispatch first, then forward-project
that same prefix for world calibration. No Raw firmware assumptions or supply.
The original complete eleven-field GetListReaderPrefixPost remains unchanged. -/
theorem admitted_get_list_reader_full_rich_prefix {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    {ceiling : Nat} (bounded : (before.regs .sp).toNat≤ceiling)
    (initial : Compatible before world)
    {limit : Nat} (spare : ReaderSpareBytes before reader.finish limit)
    (spareFloor : limit<(before.regs .sp).toNat-10) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      0<result.token.length ∧ ReaderSpareBytes middle reader.finish limit ∧ Compatible middle after := by
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,←rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,actual,tokenPost,returnedIp,returnedStack,callerWords,
      nonempty,lastKey,saved,classification,lowFrame,trace,compatible⟩ :=
    admitted_get_list_caller_finite_token_return_classified_events_prefix
      transport keyboardAvailable videoAvailable rep.evaluation rep.symbols code entry forward cs es ss
      lower upper fields tableSeparate zero room machineObserved bounded initial
  have canonicalTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    unfold AssemblyReader.scanEvents
    rw [rep.environment]
    exact trace
  have tokenBios := admitted_prefix_actual_bios actual
  have represented := assembly_reader_scan_return_original_world_rep rep observed tokenPost tokenBios canonicalTrace
  have returnBound : ((getTokenReturn stopped).regs .sp).toNat≤ceiling := by
    rw [returnedStack]
    exact bounded
  obtain ⟨dispatchPrefix,dispatchCode,frame,dispatchCompatible⟩ :=
    admitted_get_list_dispatch_two_prefix transport tokenPost.code returnedIp returnBound compatible
  have branch := get_list_token_dispatch_post tokenPost classification frame dispatchCode
  have whole : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
      ((2+(count+3))+2) before (getListDispatch (getTokenReturn stopped)) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    simpa only [List.append_nil,canonicalTrace] using actual.append_prefix dispatchPrefix
  have middleRep : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getListDispatch (getTokenReturn stopped)) after :=
    ⟨get_list_dispatch_eval_memory represented.evaluation branch.frame,branch.symbols,branch.pending,represented.environment⟩
  have callRegs := get_list_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have unchanged : loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=
        loadWord (getTokenReturn stopped) .ss offset := by
      simp only [loadWord,branch.frame.memory,branch.frame.segments]
    exact unchanged.trans (callerWords offset above bound)
  have post : GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) after result :=
    ⟨middleRep,branch.code,branch.entry,branch.token,
      (congrFun branch.frame.registers .sp).trans returnedStack,
      branch.frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      branch.frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      branch.frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      branch.frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun branch.frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx),caller⟩
  have prefixSpare : ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit := by
    apply read_token_return_original_spare_bytes spare post.segments rep.evaluation.heap.ds spareFloor
    intro point bootLow bootHigh below
    exact (congrFun frame.memory point).trans (lowFrame point bootLow bootHigh below)
  have opening := get_token_reader_delimiter (delimiter := 40) (by decide) machineObserved saved
  have openingClassification : readByteReg (getListDispatch (getTokenReturn stopped)) .al=40 ↔ result.token=[40] := by
    simpa only [readByteReg,frame.registers] using opening
  have destination : ((getListDispatch (getTokenReturn stopped)).regs .di).toNat=
      32768+4*reader.eval.data.next+result.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have wholeBios := admitted_prefix_actual_bios whole
  exact ⟨_,_,after,whole,bios_execution_steps wholeBios,wholeBios,post,openingClassification,destination,nonempty,prefixSpare,dispatchCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListReaderRichPrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListReaderRichPrefixCurrentDraft.admitted_get_list_reader_full_rich_prefix


namespace SectorLisp.X86.FirmwareAdmittedReadReaderPrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReadTokenReturnEventsDraft FirmwareAdmittedReaderWorldCurrentDraft
open FirmwareAdmittedReadTokenSparePostDraft

/- NONIMPORT / SOURCE_ONLY: caller182113, world44, spare36 and original GetObjectReaderPrefix.
Construct the genuine prefix before its forward world calibration. No Raw firmware environment. -/
theorem admitted_get_object_reader_full_spare_prefix {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {limit ceiling : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (spare : ReaderSpareBytes before reader.finish limit) (separate : limit<(before.regs .sp).toNat-10)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ count middle after,
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat) count before middle world after
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetObjectReaderPrefixPost reader before middle after result ∧ ReaderSpareBytes middle reader.finish limit ∧
      Compatible middle after := by
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,←rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,actual,tokenPost,returnedIp,returnedStack,callerWords,
      nonempty,lastKey,saved,classification,lowFrame,trace,compatible⟩ :=
    admitted_read_caller_finite_token_return_classified_events_prefix
      transport keyboardAvailable videoAvailable rep.evaluation rep.symbols code entry forward cs es ss
      lower upper fields tableSeparate zero room machineObserved bounded initial
  have canonicalTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    unfold AssemblyReader.scanEvents
    rw [rep.environment]
    exact trace
  have actualBios := admitted_prefix_actual_bios actual
  have represented := assembly_reader_scan_return_original_world_rep rep observed tokenPost actualBios canonicalTrace
  have destination : ((getTokenReturn stopped).regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
    rw [tokenPost.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := tokenPost.tokenRep.bound
    omega
  have callRegs := get_object_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have post : GetObjectReaderPrefixPost reader before (getTokenReturn stopped) after result :=
    ⟨represented,tokenPost.code,returnedIp,tokenPost.tokenRep,classification,destination,nonempty,returnedStack,
      tokenPost.segments.trans callRegs.2.2.1,
      tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2),
      tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2),
      tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2),
      (tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx,callerWords⟩
  have preserved := read_token_return_original_spare_bytes spare post.segments rep.evaluation.heap.ds separate lowFrame
  have whole : AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat) (2+(count+3)) before
      (getTokenReturn stopped) world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    simpa only [canonicalTrace] using actual
  have bios := admitted_prefix_actual_bios whole
  exact ⟨_,_,after,whole,bios_execution_steps bios,bios,post,preserved,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReadReaderPrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReadReaderPrefixDraft.admitted_get_object_reader_full_spare_prefix



namespace SectorLisp.X86.FirmwareAdmittedGetListClosingCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListReaderSparePrefixCurrentDraft FirmwareAdmittedGetListNilCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Actual full caller/scan/dispatch prefix93 plus
real NIL XOR/RET2. No child result, successful machine endpoint or extra empty
RAM is assumed. The original caller first-return boundary and full Reader post
are preserved; this is the ReadList.nil branch, not complete Reader recursion. -/
theorem admitted_get_list_closing_full_first_return {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (initial : Compatible before world)
    {limit : Nat} (spare : ReaderSpareBytes before reader.finish limit)
    (spareFloor : limit<(before.regs .sp).toNat-10)
    (closing : result.token=[41]) (auxiliary : Bool) :
    ∃ count out after,
      AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
        count before out world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      AssemblyReader.ReadList (tokenReaderContext before) reader
        (AssemblyReader.scanState (tokenReaderContext before) reader result) (.atom 0)
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ReaderProcedurePost reader (AssemblyReader.scanState (tokenReaderContext before) reader result)
        before out after (.atom 0) ∧
      ReaderSpareBytes out reader.finish limit ∧ Compatible out after := by
  obtain ⟨count,middle,after,actual,steps,bios,pre,middleSpare,middleCompatible⟩ :=
    admitted_get_list_reader_full_spare_prefix transport keyboardAvailable videoAvailable rep code entry room
      forward cs es ss lower upper fields tableSeparate zero observed (Nat.le_refl _) initial spare spareFloor
  have nilEntry : middle.ip=371 := by
    rw [pre.entry]
    simp only [if_pos closing]
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [pre.stack]
    exact upper
  have scanSpare : ReaderSpareBytes middle
      (AssemblyReader.scanState (tokenReaderContext before) reader result).finish limit := middleSpare
  obtain ⟨nilUntil,nilPost,nilSpare,nilSteps,nilBios,nilCompatible⟩ :=
    admitted_get_list_nil_first_return transport pre.representation scanSpare pre.code nilEntry
      middleUpper auxiliary middleCompatible
  have suffix : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      2 middle (getListNilReturn auxiliary middle) after after [] := by
    simpa only [pre.stack] using nilUntil
  have whole : AdmittedBiosUntil Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
      (count+2) before (getListNilReturn auxiliary middle) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    simpa only [List.append_nil] using actual.append_until suffix
  have models := admitted_until_actual_models whole
  exact ⟨_,_,after,whole,models.2,models.1,AssemblyReader.ReadList.nil observed closing,
    get_list_reader_prefix_return_transport pre nilPost upper,nilSpare,nilCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListClosingCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListClosingCurrentDraft.admitted_get_list_closing_full_first_return



namespace SectorLisp.X86.FirmwareAdmittedGetListBudgetPrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListReaderRichPrefixCurrentDraft

/- NONIMPORT / SOURCE_ONLY. The complete original ListStack budget derivation
is retained. The genuine rich prefix replaces Raw firmware supply/assumptions;
all token/source-room/continuation-resource/spare fields remain. -/
theorem admitted_get_list_reader_spare_budget_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value events budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (spare : ReaderSpareBytes before reader.finish limit) (limitFloor : limit<(before.regs .sp).toNat-budget)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {ceiling : Nat} (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat)
        count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧ 0<result.token.length ∧
      ReaderSpareBytes middle (AssemblyReader.scanState (tokenReaderContext before) reader result).finish limit ∧
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat budget ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 ∧ Compatible middle after := by
  have semantic := AssemblyReader.list_stack_semantics certificate
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨count,middle,after,actual,steps,bios,post,classification,destination,nonempty,preserved,compatible⟩ :=
    admitted_get_list_reader_full_rich_prefix transport keyboardAvailable videoAvailable rep code entry scratch
      forward cs es ss input.lower input.upper input.fields input.table zero observed bounded initial spare (by omega)
  have continuation := AssemblyReader.reader_resources_scan (context := tokenReaderContext before)
    observed resources (Nat.le_refl budget)
  have actualResources : AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat budget := by simpa only [post.stack] using continuation
  have sourceRoom := reader_scan_token_source_room observed heap.1 resources
  exact ⟨count,middle,after,actual,steps,bios,post,classification,destination,nonempty,preserved,actualResources,sourceRoom,compatible⟩


end SectorLisp.X86.FirmwareAdmittedGetListBudgetPrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListBudgetPrefixCurrentDraft.admitted_get_list_reader_spare_budget_prefix


namespace SectorLisp.X86.FirmwareAdmittedReadWholePrefixDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReadReaderPrefixDraft

/- NONIMPORT / SOURCE_ONLY: full genuine READ182 prefix, original whole-resource pure transports. -/
theorem admitted_get_object_reader_whole_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected) {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget objectBudget limit : Nat}
    (certificate : AssemblyReader.ReadStack (tokenReaderContext before) reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (smaller : objectBudget≤budget)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0)
    {ceiling : Nat} (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      AdmittedBiosPrefix Protected (fun st => ceiling<(st.regs .sp).toNat) count before middle world after
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧ ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetObjectReaderPrefixPost reader before middle after result ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat objectBudget limit ∧
      ReaderSpareBytes middle (AssemblyReader.scanState (tokenReaderContext before) reader result).finish limit ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 ∧ Compatible middle after := by
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  have limitFloor := whole.names.limitFloor
  obtain ⟨count,middle,after,actual,steps,bios,pre,preserved,compatible⟩ :=
    admitted_get_object_reader_full_spare_prefix transport keyboardAvailable videoAvailable spare (by omega)
      rep code entry scratch forward cs es ss input.lower input.upper input.fields input.table zero observed bounded initial
  have continuation := AssemblyReader.reader_whole_resources_scan (context := tokenReaderContext before)
    observed whole smaller
  have actualWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat objectBudget limit := by simpa only [pre.stack] using continuation
  have sourceRoom := reader_scan_token_source_room observed heap.1 whole.resources
  exact ⟨count,middle,after,actual,steps,bios,pre,actualWhole,preserved,sourceRoom,compatible⟩


end SectorLisp.X86.FirmwareAdmittedReadWholePrefixDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReadWholePrefixDraft.admitted_get_object_reader_whole_prefix



namespace SectorLisp.X86.FirmwareAdmittedListMachinePrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedGetListBudgetPrefixCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Original machine-entry context and whole-resource
continuation are retained. Genuine prefix replaces unrestricted Raw environment. -/
theorem admitted_list_machine_whole_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (initial : Compatible before world)
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (pre : ReaderMachineEntry reader before world 288) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      AdmittedBiosPrefix Protected (fun st => (before.regs .sp).toNat<(st.regs .sp).toNat)
        count before middle world after (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after
        (if result.token=[41] then 371 else 295) ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (middle.regs .sp).toNat budget limit ∧
      ReaderSpareBytes middle (AssemblyReader.scanState readerMachineContext reader result).finish limit ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      32768+4*(AssemblyReader.scanState readerMachineContext reader result).eval.data.next+
        result.token.length+1<65536 ∧ Compatible middle after := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have actualCertificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value events budget := by
    rw [context]
    exact certificate
  obtain ⟨count,middle,after,actual,steps,bios,prepared,classification,destination,nonempty,preserved,resources,sourceRoom,compatible⟩ :=
    admitted_get_list_reader_spare_budget_prefix actualCertificate whole.resources spare whole.names.limitFloor observed
      transport keyboardAvailable videoAvailable (Nat.le_refl _) initial pre.representation pre.code pre.entry
      pre.forward pre.cs pre.es pre.ss zero
  have machine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after
      (if result.token=[41] then 371 else 295) :=
    ⟨by simpa only [context] using prepared.representation,prepared.code,prepared.entry,
      prepared.direction.trans pre.forward,(congrFun prepared.segments .cs).trans pre.cs,
      (congrFun prepared.segments .es).trans pre.es,(congrFun prepared.segments .ss).trans pre.ss,
      prepared.bx.trans pre.bx⟩
  have continuation := AssemblyReader.reader_whole_resources_scan (context := readerMachineContext)
    observed whole (Nat.le_refl budget)
  have actualWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      output (middle.regs .sp).toNat budget limit := by
    simpa only [prepared.stack] using continuation
  exact ⟨count,middle,after,by simpa only [context] using actual,steps,by simpa only [context] using bios,prepared,machine,actualWhole,
    by simpa only [context] using preserved,classification,destination,by simpa only [context] using sourceRoom,compatible⟩


end SectorLisp.X86.FirmwareAdmittedListMachinePrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListMachinePrefixCurrentDraft.admitted_list_machine_whole_prefix


namespace SectorLisp.X86.FirmwareAdmittedReaderTokenHandlerDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReaderMotivesDraft FirmwareAdmittedReadWholePrefixDraft

/- NONIMPORT / SOURCE_ONLY. The original ReadStack.token handler consumes only
its uniform original object IH, at the genuinely constructed prepared185 entry. -/
theorem admitted_read_machine_token_realizes
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (certificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value events budget)
    (objectIH : AdmittedObjectMachineRealizes Compatible Protected result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value events budget) :
    AdmittedReadMachineRealizes Compatible Protected reader output value
      (AssemblyReader.scanEvents readerMachineContext reader result++events) (AssemblyReader.readStackBudget budget) := by
  intro st world limit whole spare pre initial
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have actualCertificate : AssemblyReader.ReadStack (tokenReaderContext st) reader output value
      (AssemblyReader.scanEvents readerMachineContext reader result++events) (AssemblyReader.readStackBudget budget) := by
    rw [context]
    exact AssemblyReader.ReadStack.token observed certificate
  have smaller : budget≤AssemblyReader.readStackBudget budget := Nat.le_max_right _ _
  obtain ⟨prefixCount,middle,scanWorld,actual,prefixSteps,prefixBios,prepared,continuation,preserved,sourceRoom,middleCompatible⟩ :=
    admitted_get_object_reader_whole_prefix transport keyboardAvailable videoAvailable actualCertificate whole spare smaller
      observed pre.representation pre.code pre.entry pre.forward pre.cs pre.es pre.ss zero (Nat.le_refl _) initial
  have machine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle scanWorld 185 :=
    ⟨by simpa only [context] using prepared.representation,prepared.code,prepared.entry,
      prepared.direction.trans pre.forward,(congrFun prepared.segments .cs).trans pre.cs,
      (congrFun prepared.segments .es).trans pre.es,(congrFun prepared.segments .ss).trans pre.ss,
      prepared.bx.trans pre.bx⟩
  have objectEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      middle scanWorld result.token :=
    ⟨machine,prepared.token,prepared.destination,prepared.classification,by simpa only [context] using sourceRoom⟩
  have childWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      output (middle.regs .sp).toNat budget limit := by simpa only [context] using continuation
  have childSpare : ReaderSpareBytes middle (AssemblyReader.scanState readerMachineContext reader result).finish limit := by
    simpa only [context] using preserved
  obtain ⟨objectCount,out,after,objectUntil,post,finalSpare,compatible⟩ :=
    objectIH childWhole childSpare objectEntry middleCompatible
  have actualPost : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext st) reader result)
      output middle out after value := by simpa only [context] using post
  have suffix : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      objectCount middle out scanWorld after events := by simpa only [prepared.stack] using objectUntil
  have complete : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      (prefixCount+objectCount) st out world after (AssemblyReader.scanEvents readerMachineContext reader result++events) := by
    simpa only [context] using actual.append_until suffix
  exact ⟨prefixCount+objectCount,out,after,complete,
    get_object_reader_prefix_return_transport prepared actualPost whole.resources.stackUpper,finalSpare,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderTokenHandlerDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReaderTokenHandlerDraft.admitted_read_machine_token_realizes


namespace SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReaderMotivesDraft FirmwareAdmittedReadAtomNatWholeDraft FirmwareAdmittedReadDispatchDraft
open FirmwareAdmittedGetListClosingCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Three exact original ReadStack.rec cases.
Genuine atom/NIL are constructed; the list child is only the original uniform induction result. -/
theorem admitted_object_machine_atom_realizes
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {token : List Byte}
    (different : token≠[40]) (nonempty : token≠[]) :
    AdmittedObjectMachineRealizes Compatible Protected token reader (AssemblyReader.internState reader token)
      (.atom (internName token reader.records reader.finish).symbol) [] AssemblyReader.localStackAllowance := by
  intro st world limit whole spare pre initial
  obtain ⟨count,out,run,post,preserved,compatible⟩ :=
    admitted_get_object_atom_whole_resource_nat_first_return (context := readerMachineContext) transport
      (AssemblyReader.ObjectStack.atom different nonempty) different whole spare pre.sourceRoom
      pre.machine.representation pre.token pre.destination pre.classification pre.machine.code pre.machine.entry
      pre.machine.es pre.machine.forward (reader_machine_entry_context pre.machine).2 pre.machine.cs pre.machine.ss initial
  exact ⟨count,out,world,run,post,preserved,compatible⟩

theorem admitted_object_machine_list_realizes
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (listIH : AdmittedListMachineRealizes Compatible Protected reader output value events budget) :
    AdmittedObjectMachineRealizes Compatible Protected [40] reader output value events budget := by
  intro st world limit whole spare pre initial
  have opening := pre.classification.mpr rfl
  obtain ⟨actual,loaded,frame,middleCompatible⟩ :=
    admitted_read_dispatch_two_prefix transport pre.machine.code pre.machine.entry (Nat.le_refl _) initial
  have target : (getObjectDispatch st).ip=288 := by
    have opened : readByteReg st .al=BitVec.ofNat 8 40 := opening
    have destination := frame.entry
    rw [if_pos opened] at destination
    exact destination
  have represented : AssemblyReaderRep reader (getObjectDispatch st) world :=
    ⟨get_object_dispatch_eval_memory pre.machine.representation.evaluation frame,
      get_object_symbol_scan pre.machine.representation.symbols frame,
      by simpa only [readByteReg,frame.registers] using pre.machine.representation.pending,
      pre.machine.representation.environment⟩
  have childEntry : ReaderMachineEntry reader (getObjectDispatch st) world 288 :=
    ⟨represented,loaded,target,frame.direction.trans pre.machine.forward,
      (congrFun frame.segments .cs).trans pre.machine.cs,(congrFun frame.segments .es).trans pre.machine.es,
      (congrFun frame.segments .ss).trans pre.machine.ss,(congrFun frame.registers .bx).trans pre.machine.bx⟩
  have childWhole : AssemblyReader.ReaderWholeResources reader output
      ((getObjectDispatch st).regs .sp).toNat budget limit := by simpa only [frame.registers] using whole
  have childSpare := get_object_dispatch_spare_bytes spare frame
  obtain ⟨count,out,after,listUntil,post,preserved,compatible⟩ := listIH childWhole childSpare childEntry middleCompatible
  have suffix : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      count (getObjectDispatch st) out world after events := by simpa only [frame.registers] using listUntil
  have complete : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      (2+count) st out world after events := by simpa only [List.nil_append] using actual.append_until suffix
  exact ⟨2+count,out,after,complete,get_object_dispatch_reader_post frame post,preserved,compatible⟩

theorem admitted_list_machine_nil_realizes
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) (closing : result.token=[41]) :
    AdmittedListMachineRealizes Compatible Protected reader (AssemblyReader.scanState readerMachineContext reader result)
      (.atom 0) (AssemblyReader.scanEvents readerMachineContext reader result) AssemblyReader.localStackAllowance := by
  intro st world limit whole spare pre initial
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have input := AssemblyReader.reader_budget_scan_resources
    (reader := reader) (output := AssemblyReader.scanState readerMachineContext reader result)
    (Nat.le_refl _) (Nat.le_refl _) whole.resources (by change 10≤16; decide)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using input.scratch
  have floor : limit<(st.regs .sp).toNat-10 := by
    have bound := whole.names.limitFloor
    change limit<(st.regs .sp).toNat-16 at bound
    omega
  obtain ⟨count,out,after,run,steps,bios,semantic,post,preserved,compatible⟩ :=
    admitted_get_list_closing_full_first_return transport keyboardAvailable videoAvailable pre.representation
      pre.code pre.entry room pre.forward pre.cs pre.es pre.ss input.lower input.upper input.fields input.table
      zero observed initial spare floor closing false
  refine ⟨count,out,after,?_,?_,preserved,compatible⟩
  · simpa only [context] using run
  · simpa only [context] using post

end SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_object_machine_atom_realizes
#print axioms SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_object_machine_list_realizes
#print axioms SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_list_machine_nil_realizes



namespace SectorLisp.X86.FirmwareAdmittedListMachineConsCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReaderMotivesDraft FirmwareAdmittedListMachinePrefixCurrentDraft
open FirmwareAdmittedGetListWholeHeadCurrentDraft FirmwareAdmittedGetListWholeTailCurrentDraft
open FirmwareAdmittedGetListConsWholeCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Original ListStack.cons constructor handler with
uniform head/tail induction results. All actual child entries, resources,
spare regions and compatibility are derived before applying each IH. The whole
288 first-return is constructed from genuine prefixes and the actual branch;
no successful cons handler is added as a final theorem premise. -/
theorem admitted_list_machine_cons_realizes {reader headState tailState : AssemblyReader.ReaderState}
    {result : TokenScanResult} {head tail : Ptr} {headEvents tailEvents : List BiosEvent}
    {headBudget tailBudget : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) (nonclosing : result.token≠[41])
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (headIH : AdmittedObjectMachineRealizes Compatible Protected result.token (AssemblyReader.scanState readerMachineContext reader result)
      headState head headEvents headBudget)
    (tailIH : AdmittedListMachineRealizes Compatible Protected headState tailState tail tailEvents tailBudget) :
    AdmittedListMachineRealizes Compatible Protected reader (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents)
      (AssemblyReader.listStackBudget headBudget tailBudget) := by
  intro st world limit whole spare pre initial
  obtain ⟨prefixCount,middle,scanWorld,actualPrefix,prefixSteps,prefixBios,prepared,scannedEntry,branchWhole,branchSpare,
      classification,destination,sourceRoom,prefixCompatible⟩ :=
    admitted_list_machine_whole_prefix transport keyboardAvailable videoAvailable initial (AssemblyReader.ListStack.cons observed nonclosing headCertificate tailCertificate)
      whole spare observed pre
  have branchEntry : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle scanWorld 295 := by
    simpa only [if_neg nonclosing] using scannedEntry
  obtain ⟨headCall,headCallCompatible,headPre,headRep,headWhole,headSpare,headClassification,headDestination⟩ :=
    admitted_get_list_whole_head_entry transport (Nat.le_refl _) prefixCompatible headCertificate tailCertificate branchWhole branchSpare branchEntry.representation
      prepared.token classification destination branchEntry.code branchEntry.entry branchEntry.cs branchEntry.ss
  have headMachine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      (getListObjectCall middle) scanWorld 185 :=
    ⟨headRep,headPre.code,headPre.entry,
      (congrArg (fun flags => flags.direction) headPre.flags).trans branchEntry.forward,
      (congrFun headPre.segments .cs).trans branchEntry.cs,(congrFun headPre.segments .es).trans branchEntry.es,
      (congrFun headPre.segments .ss).trans branchEntry.ss,(headPre.registers .bx (by decide)).trans branchEntry.bx⟩
  have headEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      (getListObjectCall middle) scanWorld result.token :=
    ⟨headMachine,headPre.tokenRep,headDestination,headClassification,sourceRoom⟩
  obtain ⟨headCount,headReturn,headWorld,headUntil,headPost,headSpareOut,headCompatible⟩ :=
    headIH headWhole headSpare headEntry headCallCompatible
  obtain ⟨tailCall,tailCallCompatible,tailPre,tailRep,tailWhole,tailSpare⟩ :=
    admitted_get_list_whole_tail_entry transport (Nat.le_refl _) headCompatible headCertificate tailCertificate branchWhole headPre headPost headSpareOut
      branchEntry.forward branchEntry.cs branchEntry.es branchEntry.ss branchEntry.bx
  have headBx : headReturn.regs .bx=2 := headPost.bx.trans headMachine.bx
  have tailEntry : ReaderMachineEntry headState (getListTailCall headReturn) headWorld 288 :=
    ⟨tailRep,tailPre.code,tailPre.entry,tailPre.forward,tailPre.cs,tailPre.es,tailPre.ss,
      (tailPre.registers .bx (by decide)).trans headBx⟩
  obtain ⟨tailCount,tailReturn,tailWorld,tailUntil,tailPost,tailSpareOut,tailCompatible⟩ :=
    tailIH tailWhole tailSpare tailEntry tailCallCompatible
  obtain ⟨branchUntil,branchSteps,branchBios,branchPost,branchSpareOut,branchCompatible⟩ :=
    admitted_get_list_cons_whole_first_return transport prefixCompatible branchEntry.representation prepared.token branchEntry.code branchEntry.entry
    (by omega) headCertificate tailCertificate branchWhole headUntil headPost headSpareOut tailUntil tailPost tailSpareOut
    branchEntry.forward branchEntry.cs branchEntry.es branchEntry.ss branchEntry.bx
  have context := (reader_machine_entry_context pre).1
  have actualPost : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext st) reader result)
      (AssemblyReader.allocState tailState head tail) middle (getListCons tailReturn) tailWorld
      (.cell tailState.eval.data.next) := by simpa only [context] using branchPost
  have common := get_list_reader_prefix_return_transport prepared actualPost whole.resources.stackUpper
  have branchSuffix : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      (1+headCount+2+tailCount+8) middle (getListCons tailReturn) scanWorld tailWorld (headEvents++tailEvents) := by
    simpa only [prepared.stack] using branchUntil
  have actual : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      (prefixCount+(1+headCount+2+tailCount+8)) st (getListCons tailReturn) world tailWorld
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents) := by
    simpa only [List.append_assoc] using actualPrefix.append_until branchSuffix
  exact ⟨prefixCount+(1+headCount+2+tailCount+8),getListCons tailReturn,tailWorld,
    actual,common,branchSpareOut,branchCompatible⟩


end SectorLisp.X86.FirmwareAdmittedListMachineConsCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedListMachineConsCurrentDraft.admitted_list_machine_cons_realizes


namespace SectorLisp.X86.FirmwareAdmittedReaderMutualForwardDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReaderMotivesDraft

/- NONIMPORT / SOURCE_ONLY. Exact original ReadStack/ObjectStack/ListStack recursors
and five constructor binder lists. Their motives retain every original whole-resource,
spare, input/output/value/event/budget and entry index, with initial Compatible.
All five cases use actual genuine providers. No reader-success handler, recursive
machine endpoint, Raw firmware environment or expected output is added as a premise.
The universal Observed half and original evaluator READ17 integration remain separate. -/
macro "admitted_reader_machine_realization_branches" "(" transport:term "," keyboardAvailable:term "," videoAvailable:term ")" : tactic => `(tactic| (
  next =>
    intro st result out value events budget observed objectCertificate objectIH
    exact SectorLisp.X86.FirmwareAdmittedReaderTokenHandlerDraft.admitted_read_machine_token_realizes $transport $keyboardAvailable $videoAvailable observed objectCertificate objectIH
  next =>
    intro st token different nonempty
    exact SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_object_machine_atom_realizes $transport different nonempty
  next =>
    intro st out value events budget listCertificate listIH
    exact SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_object_machine_list_realizes $transport listCertificate listIH
  next =>
    intro st result observed closing
    exact SectorLisp.X86.FirmwareAdmittedReaderSimpleHandlersDraft.admitted_list_machine_nil_realizes $transport $keyboardAvailable $videoAvailable observed closing
  next =>
    intro st result headState tailState head tail headEvents tailEvents headBudget tailBudget
      observed nonclosing headCertificate tailCertificate headIH tailIH
    exact SectorLisp.X86.FirmwareAdmittedListMachineConsCurrentDraft.admitted_list_machine_cons_realizes $transport $keyboardAvailable $videoAvailable observed nonclosing headCertificate tailCertificate headIH tailIH
))

theorem admitted_read_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value events budget) :
    AdmittedReadMachineRealizes Compatible Protected reader output value events budget := by
  refine AssemblyReader.ReadStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReadMachineRealizes Compatible Protected input output value events budget)
    (motive_2 := fun token input output value events budget _ => AdmittedObjectMachineRealizes Compatible Protected token input output value events budget)
    (motive_3 := fun input output value events budget _ => AdmittedListMachineRealizes Compatible Protected input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_machine_realization_branches (transport,keyboardAvailable,videoAvailable)

theorem admitted_object_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {token : List Byte} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (certificate : AssemblyReader.ObjectStack readerMachineContext token reader output value events budget) :
    AdmittedObjectMachineRealizes Compatible Protected token reader output value events budget := by
  refine AssemblyReader.ObjectStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReadMachineRealizes Compatible Protected input output value events budget)
    (motive_2 := fun token input output value events budget _ => AdmittedObjectMachineRealizes Compatible Protected token input output value events budget)
    (motive_3 := fun input output value events budget _ => AdmittedListMachineRealizes Compatible Protected input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_machine_realization_branches (transport,keyboardAvailable,videoAvailable)

theorem admitted_list_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboardAvailable : AdmittedKeyboardAvailability Compatible Protected)
    (videoAvailable : AdmittedTeletypeAvailability Compatible Protected)
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget) :
    AdmittedListMachineRealizes Compatible Protected reader output value events budget := by
  refine AssemblyReader.ListStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReadMachineRealizes Compatible Protected input output value events budget)
    (motive_2 := fun token input output value events budget _ => AdmittedObjectMachineRealizes Compatible Protected token input output value events budget)
    (motive_3 := fun input output value events budget _ => AdmittedListMachineRealizes Compatible Protected input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_machine_realization_branches (transport,keyboardAvailable,videoAvailable)


end SectorLisp.X86.FirmwareAdmittedReaderMutualForwardDraft
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualForwardDraft.admitted_read_stack_machine_forward
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualForwardDraft.admitted_object_stack_machine_forward
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualForwardDraft.admitted_list_stack_machine_forward

namespace SectorLisp.X86.FirmwareAdmittedReaderFirstModelsCurrentDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedKeyboardAvailabilityDraft FirmwareAdmittedTeletypeAvailabilityDraft
open FirmwareAdmittedReaderMutualForwardDraft

/- SOURCE_ONLY / NOT_CHECKED. Exact original three First resource recursors
provide the actual SAME execution. The 8086 and BIOS models are derived from
that execution, with no backward/raw/environment or successful-trace oracle. -/
theorem admitted_reader_read_original_first_goal_with_models
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboard : AdmittedKeyboardAvailability Compatible Protected)
    (teletype : AdmittedTeletypeAvailability Compatible Protected)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ReadStack readerMachineContext input output value events budget) :
    ∀ {before : State} {world : BiosWorld} {limit : Nat},
      AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
      ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 182 →
      Compatible before world →
      ∃ count actual next,
        AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          count before actual world next events ∧
        ReaderProcedurePost input output before actual next value ∧ ReaderSpareBytes actual output.finish limit ∧
        ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events ∧
        Compatible actual next := by
  intro before world limit whole spare pre initial
  obtain ⟨count,actual,next,run,post,preserved,compatible⟩ :=
    admitted_read_stack_machine_forward transport keyboard teletype certificate whole spare pre initial
  have models := admitted_until_actual_models run
  exact ⟨count,actual,next,run,post,preserved,models.2,models.1,compatible⟩

theorem admitted_reader_object_original_first_goal_with_models
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboard : AdmittedKeyboardAvailability Compatible Protected)
    (teletype : AdmittedTeletypeAvailability Compatible Protected)
    {input output : AssemblyReader.ReaderState} {token : List Byte}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ObjectStack readerMachineContext token input output value events budget) :
    ∀ {before : State} {world : BiosWorld} {limit : Nat},
      AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
      ReaderSpareBytes before input.finish limit → ReaderObjectMachineEntry input before world token →
      Compatible before world →
      ∃ count actual next,
        AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          count before actual world next events ∧
        ReaderProcedurePost input output before actual next value ∧ ReaderSpareBytes actual output.finish limit ∧
        ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events ∧
        Compatible actual next := by
  intro before world limit whole spare pre initial
  obtain ⟨count,actual,next,run,post,preserved,compatible⟩ :=
    admitted_object_stack_machine_forward transport keyboard teletype certificate whole spare pre initial
  have models := admitted_until_actual_models run
  exact ⟨count,actual,next,run,post,preserved,models.2,models.1,compatible⟩

theorem admitted_reader_list_original_first_goal_with_models
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (keyboard : AdmittedKeyboardAvailability Compatible Protected)
    (teletype : AdmittedTeletypeAvailability Compatible Protected)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext input output value events budget) :
    ∀ {before : State} {world : BiosWorld} {limit : Nat},
      AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
      ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 288 →
      Compatible before world →
      ∃ count actual next,
        AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          count before actual world next events ∧
        ReaderProcedurePost input output before actual next value ∧ ReaderSpareBytes actual output.finish limit ∧
        ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events ∧
        Compatible actual next := by
  intro before world limit whole spare pre initial
  obtain ⟨count,actual,next,run,post,preserved,compatible⟩ :=
    admitted_list_stack_machine_forward transport keyboard teletype certificate whole spare pre initial
  have models := admitted_until_actual_models run
  exact ⟨count,actual,next,run,post,preserved,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderFirstModelsCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderFirstModelsCurrentDraft.admitted_reader_read_original_first_goal_with_models
#print axioms SectorLisp.X86.FirmwareAdmittedReaderFirstModelsCurrentDraft.admitted_reader_object_original_first_goal_with_models
#print axioms SectorLisp.X86.FirmwareAdmittedReaderFirstModelsCurrentDraft.admitted_reader_list_original_first_goal_with_models