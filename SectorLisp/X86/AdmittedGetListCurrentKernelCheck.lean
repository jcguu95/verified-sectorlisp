import SectorLisp.X86.AdmittedTokenCurrentKernelCheck
import SectorLisp.X86.TokenScanDelimiter
import SectorLisp.X86.GetListDispatch
import SectorLisp.X86.AdmittedReaderWorldKernelCheck
import SectorLisp.X86.GetListReaderPrefix
import SectorLisp.X86.GetListTokenCallSite
import SectorLisp.X86.ReaderTokenSourceResources
import SectorLisp.X86.AdmittedReaderTokenSpareKernelCheck
import SectorLisp.X86.GetListNilWholeExecution
import SectorLisp.X86.GetListReaderPrefixReturn
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.AdmittedSpCutKernelCheck
import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetListObjectCallSite
import SectorLisp.X86.GetListTailPrelude
import SectorLisp.X86.GetListCons
import SectorLisp.X86.AdmittedEvlisConsKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.GetListConsWholeExecution

/- NONIMPORT / SOURCE_ONLY. Companion to the existing Return91 implementation;
returns its three actually extracted CPU edges as a SAME parent prefix.
Current common343 and complete Token chain are exact source dependencies,
not invented future imports or formal qualification. -/
namespace SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The native CPU-head draft must be
loaded separately. This consumes the supplied SAME original-parent natural-SP
run at118. It does not retarget an IP118 scanner run into a caller run. -/
theorem admitted_token_return_three_parent_suffix_with_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {scratch finish allowance count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {world after : BiosWorld} {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=118) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn before) out world after events ∧
      ArchitectureCore.Steps 3 before (getTokenReturn before) ∧
      GetTokenReturnPost semantic before (getTokenReturn before) scratch token ∧
      (getTokenReturn before).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn before).memory point=before.memory point) ∧
      Compatible (getTokenReturn before) world ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        3 before (getTokenReturn before) world world [] := by
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := ready.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have bounded : (before.regs .sp).toNat≤(original.regs .sp).toNat := by omega
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail,firstCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport ready.code .terminate entry active initial run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .terminate) 2 before=
      getTokenTerminate before := rfl
  simp only [getTokenSiteLength] at firstTail firstCompatible
  rw [firstFixed] at firstTail firstCompatible
  have termPost := (get_token_terminate_execution ready.code entry world).2.2.1
  have termCode := get_token_terminate_code ready.code ready.cs ready.representation.heap.ds
    (by have high := ready.heapSeparate; omega)
  have termSp : (getTokenTerminate before).regs .sp=before.regs .sp :=
    congrFun termPost.registers .sp
  have termActive : ¬(original.regs .sp).toNat<((getTokenTerminate before).regs .sp).toNat := by
    rw [termSp]
    exact active
  obtain ⟨secondAux,secondCount,secondCost,secondFrame,secondTail,secondCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport termCode .restore termPost.entry
      termActive firstCompatible firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .restore) 1
      (getTokenTerminate before)=getTokenRestore before := rfl
  simp only [getTokenSiteLength] at secondTail secondCompatible
  rw [secondFixed] at secondTail secondCompatible
  have restoreCode : RuntimeCodeLoaded (getTokenRestore before) := termCode
  have restoreEntry : (getTokenRestore before).ip=121 := by
    change (getTokenTerminate before).ip+1=121
    rw [termPost.entry]
    rfl
  have restoreSp : (getTokenRestore before).regs .sp=before.regs .sp := termSp
  have restoreActive : ¬(original.regs .sp).toNat<((getTokenRestore before).regs .sp).toNat := by
    rw [restoreSp]
    exact active
  obtain ⟨thirdAux,remaining,thirdCost,thirdFrame,tail,compatible⟩ :=
    admitted_token_until_cpu_head_compatible transport restoreCode .returned restoreEntry
      restoreActive secondCompatible secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .returned) 1
      (getTokenRestore before)=getTokenReturn before := rfl
  simp only [getTokenSiteLength] at tail compatible
  rw [thirdFixed] at tail compatible
  have full := get_token_return_execution ready.representation ready.prefix ready.destination zero
    ready.code entry ready.cs ready.ss ready.heapSeparate ready.upper world
  have returnedStack : (getTokenReturn before).regs .sp=original.regs .sp := by
    rw [full.2.2.1.stack,stack]
    exact intern_saved_stack_pop (original.regs .sp)
  have frame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn before).memory point=before.memory point := by
    intro point protection
    exact get_token_return_lower_frame ready entry zero full.1 world protection
  have firstStep : RuntimeCore.Step before (getTokenTerminate before) :=
    ⟨firstAux,by simpa only [getTokenSiteLength,firstFixed] using
      get_token_site_step ready.code .terminate entry firstAux⟩
  have secondStep : RuntimeCore.Step (getTokenTerminate before) (getTokenRestore before) :=
    ⟨secondAux,by simpa only [getTokenSiteLength,secondFixed] using
      get_token_site_step termCode .restore termPost.entry secondAux⟩
  have thirdStep : RuntimeCore.Step (getTokenRestore before) (getTokenReturn before) :=
    ⟨thirdAux,by simpa only [getTokenSiteLength,thirdFixed] using
      get_token_site_step restoreCode .returned restoreEntry thirdAux⟩
  have frameOne : OutsideInterpreterWriteFrame before (getTokenTerminate before) := by
    simpa only [getTokenSiteLength,firstFixed] using firstFrame
  have frameTwo : OutsideInterpreterWriteFrame (getTokenTerminate before) (getTokenRestore before) := by
    simpa only [getTokenSiteLength,secondFixed] using secondFrame
  have frameThree : OutsideInterpreterWriteFrame (getTokenRestore before) (getTokenReturn before) := by
    simpa only [getTokenSiteLength,thirdFixed] using thirdFrame
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      3 before (getTokenReturn before) world world [] :=
    .cpu active firstStep frameOne
      (.cpu termActive secondStep frameTwo
        (.cpu restoreActive thirdStep frameThree (.zero _ _)))
  exact ⟨remaining,by omega,tail,full.1,full.2.2.1,returnedStack,frame,compatible,actualPrefix⟩

end SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft.admitted_token_return_three_parent_suffix_with_prefix

namespace SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenParentScannerCutDraft FirmwareAdmittedTokenFiniteObservedDraft
open FirmwareAdmittedTokenReturnObservedDraft

/- SOURCE_ONLY / UNCOMPILED. First cut the actual original parent trace,
then calibrate that constructed SAME IP118 scan using the explicitly qualified
finite-observation chain. Finally consume the real118/120/121 parent suffix.
No constructive execution is inverted and no scanner/return endpoint is input. -/
theorem admitted_token_full_parent_observed_scan_return_with_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip=88) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+3+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken (readByteReg before .dl) token world.keys=some result ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        scanCount before stopped world middleWorld scanEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        scanCount before stopped world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn stopped) out middleWorld after tailEvents ∧
      GetTokenScanPost semantic before stopped middleWorld scratch records finish result ∧
      GetTokenReturnPost (keyboardEchoState semantic result.cache) stopped
        (getTokenReturn stopped) scratch result.token ∧
      (∃ front, result.token=front++[tokenSavedByte stopped]) ∧
      32<(tokenSavedByte stopped).toNat ∧
      scanEvents=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      (getTokenReturn stopped).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      Compatible (getTokenReturn stopped) middleWorld ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+3) before (getTokenReturn stopped) world middleWorld scanEvents := by
  obtain ⟨scanCount,returnCount,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      scanUntil,parentPrefix,parentTail,stoppedCompatible,stoppedSp⟩ :=
    admitted_token_parent_actual_first_ip118_cut transport ready entry stack initial run
  obtain ⟨result,computed,scanPost,saved,nonspace,scanTrace,scanFrame,scanCompatible⟩ :=
    admitted_token_finite_actual_observed_scan transport ready entry initial scanUntil
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scanPost.registers .bx (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact zero
  have stoppedSaved : stopped.regs .sp=original.regs .sp-2 := scanPost.stack.trans stack
  obtain ⟨remaining,returnCost,tail,returnSteps,returnPost,returnedStack,returnFrame,compatible,returnPrefix⟩ :=
    admitted_token_return_three_parent_suffix_with_prefix transport scanPost.ready scanPost.entry
      stoppedZero stoppedSaved scanCompatible parentTail
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have stoppedProtection : TokenLowerProtected stopped point := by
      unfold TokenLowerProtected
      rw [scanPost.stack]
      exact protection
    exact (returnFrame point stoppedProtection).trans (scanFrame point protection)
  have completedPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+3) before (getTokenReturn stopped) world middleWorld scanEvents := by
    simpa only [List.append_nil] using parentPrefix.append_prefix returnPrefix
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,computed,scanUntil,parentPrefix,tail,scanPost,returnPost,saved,nonspace,
    scanTrace,returnedStack,lowFrame,compatible,returnSteps,completedPrefix⟩

end SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft.admitted_token_full_parent_observed_scan_return_with_prefix


/- NONIMPORT / SOURCE_ONLY. Companion to the existing complete Token86 parent
Observed chain. Real additional import: SectorLisp.X86.TokenScanDelimiter.
Requires current pending full Token parent source; no formal qualification.
Derives AL41 from that same saved-character fact, with no new input. -/
namespace SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft FirmwareAdmittedTokenFullParentObservedDraft

/- SOURCE_ONLY / UNCOMPILED. The actual MOV86 initializes DI from CX.
Original resources derive LoopReady, then the actual parent scanner/return
consumer derives its token result and full caller post. No firmware supply,
semantic successful scan, chosen endpoint or output frame is an input. -/
theorem admitted_token_entry_full_parent_observed_scan_return_complete_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {count finish : Nat} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (zero : readByteReg before .bh=0) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+4+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        (1+scanCount) before stopped world middleWorld scanEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (1+scanCount) before stopped world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn stopped) out middleWorld after tailEvents ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) middleWorld
        (32768+4*semantic.data.next) records finish result ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache ∧
      scanEvents=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      (getTokenReturn stopped).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      Compatible (getTokenReturn stopped) middleWorld ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      (readByteReg (getTokenReturn stopped) .al=40 ↔ result.token=[40]) ∧
      (readByteReg (getTokenReturn stopped) .al=41 ↔ result.token=[41]) ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+4) before (getTokenReturn stopped) world middleWorld scanEvents := by
  have two : (2 : Word).toNat=2 := by decide
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,firstCount,firstCost,firstFrame,firstTail,firstCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport code .enter entry active initial run
  have fixed : RuntimeCore.execute auxiliary (getTokenSiteInstruction .enter) 2 before=
      getTokenEnter before := rfl
  simp only [getTokenSiteLength] at firstFrame firstTail firstCompatible
  rw [fixed] at firstFrame firstTail firstCompatible
  have firstStep : RuntimeCore.Step before (getTokenEnter before) :=
    ⟨auxiliary,by simpa only [getTokenSiteLength,fixed] using get_token_site_step code .enter entry auxiliary⟩
  have pre := (get_token_enter_execution code entry world).2.2.2.1
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have enteredStack : (getTokenEnter before).regs .sp=before.regs .sp := pre.registers .sp (by decide)
  have enteredSaved : (getTokenEnter before).regs .sp=original.regs .sp-2 := enteredStack.trans stack
  have enteredZero : readByteReg (getTokenEnter before) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false,ite_true]
    rw [pre.registers .bx (by decide)]
    exact zero
  obtain ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      computed,scanUntil,parentPrefix,tail,scanPost,returnPost,saved,nonspace,scanTrace,
      returnedStack,lowFrame,compatible,returnSteps,completedPrefix⟩ :=
    admitted_token_full_parent_observed_scan_return_with_prefix transport ready pre.entry enteredZero
      enteredSaved firstCompatible firstTail
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false,ite_true]
    rw [pre.registers .dx (by decide)]
  have beforeComputed : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [← pending]
    exact computed
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scanPost.registers .bx (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact enteredZero
  have post := (get_token_scan_finish_execution scanPost stoppedZero).2.2
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter before).regs .sp).toNat≤offset.toNat := by
      rw [enteredStack]
      exact above
    have earlier : loadWord (getTokenEnter before) .ss offset=loadWord before .ss offset := by
      simp only [loadWord,pre.memory,pre.segments]
    exact (post.caller offset enteredAbove bound).trans earlier
  have returned : (getTokenReturn stopped).ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned,enteredStack]
    simp only [loadWord,pre.memory,pre.segments]
  have fullPost : GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) middleWorld
      (32768+4*semantic.data.next) records finish result :=
    ⟨post.representation,post.tokenRep,post.symbols,post.code,post.character,post.cache,post.pending,
      post.remaining,returned,by rw [post.stack,enteredStack],post.destination,
      post.segments.trans pre.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),caller,
      (fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (pre.registers reg notDi))⟩
  have wholeScan : AdmittedBiosUntil Protected (fun current => current.ip=118)
      (1+scanCount) before stopped world middleWorld scanEvents :=
    by simpa only [Nat.add_comm] using
      (AdmittedBiosUntil.cpu (by rw [entry]; decide) firstStep firstFrame scanUntil)
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (1+scanCount) before stopped world middleWorld scanEvents :=
    by simpa only [Nat.add_comm] using
      (AdmittedBiosPrefix.cpu active firstStep firstFrame parentPrefix)
  have beforeTrace : scanEvents=(world.keys.take result.consumed).flatMap
      (AssemblyReader.keyEvents (tokenReaderContext before)) := by
    have context : tokenReaderContext (getTokenEnter before)=tokenReaderContext before := by
      unfold tokenReaderContext
      simp only [readByteReg,byteRegWord,byteRegHigh,pre.registers .bx (by decide)]
    rw [context] at scanTrace
    exact scanTrace
  have beforeFrame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have enteredProtection : TokenLowerProtected (getTokenEnter before) point := by
      unfold TokenLowerProtected
      rw [enteredStack]
      exact protection
    exact (lowFrame point enteredProtection).trans (congrFun pre.memory point)
  have enterPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getTokenEnter before) world world [] :=
    .cpu active firstStep firstFrame (.zero _ _)
  have allParentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+4) before (getTokenReturn stopped) world middleWorld scanEvents := by
    simpa only [List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      enterPrefix.append_prefix completedPrefix
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,beforeComputed,wholeScan,wholePrefix,tail,fullPost,
    scan_token_nonempty beforeComputed,scan_token_last_key beforeComputed,beforeTrace,
    returnedStack,beforeFrame,compatible,returnSteps,
    get_token_reader_left_parenthesis beforeComputed
      (get_token_return_saved_character fullPost saved),
    get_token_reader_delimiter (delimiter := 41) (by decide) beforeComputed
      (get_token_return_saved_character fullPost saved),allParentPrefix⟩

end SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft.admitted_token_entry_full_parent_observed_scan_return_complete_prefix


namespace SectorLisp.X86.FirmwareAdmittedGetListDispatchObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/-- Consume the two real CPU edges from the original SAME parent trace. -/
theorem admitted_get_list_dispatch_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=291)
    (stack : before.regs .sp=original.regs .sp) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListDispatch before) out world after events ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (getListDispatch before) world world [] ∧
      RuntimeCodeLoaded (getListDispatch before) ∧
      GetListDispatchPost before (getListDispatch before) ∧
      Compatible (getListDispatch before) world := by
  have compareIp : (getListCompare before).ip=293 := by
    change before.ip+2=293
    rw [entry]
    rfl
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
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨firstAux,middleCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => ArchitectureCore.full_step_all_choices first auxiliary)
      active run
  have compareSp : (getListCompare before).regs .sp=before.regs .sp := rfl
  have compareActive : ¬(original.regs .sp).toNat<((getListCompare before).regs .sp).toNat := by
    rw [compareSp]
    exact active
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => ArchitectureCore.full_step_all_choices second auxiliary)
      compareActive firstTail
  have firstStep : RuntimeCore.Step before (getListCompare before) :=
    ⟨firstAux,ArchitectureCore.full_step_all_choices first firstAux⟩
  have secondStep : RuntimeCore.Step (getListCompare before) (getListDispatch before) :=
    ⟨secondAux,ArchitectureCore.full_step_all_choices second secondAux⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (getListDispatch before) world world [] :=
    .cpu active firstStep firstFrame (.cpu compareActive secondStep secondFrame (.zero _ _))
  have full := get_list_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,actualPrefix,full.2.2.1,full.2.2.2.1,
    actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListDispatchObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListDispatchObservedDraft.admitted_get_list_dispatch_two_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderWorldCurrentDraft FirmwareAdmittedCpuChoicesHeadDraft
open FirmwareAdmittedTokenEntryParentObservedDraft FirmwareAdmittedGetListDispatchObservedDraft

/- NONIMPORT / SOURCE_ONLY. Current TokenCurrent and the three complete-prefix
companions, the native actual CALL288 ingredients, and dispatchObserved70 must be
loaded exactly once. No future module import or qualification is claimed. -/
theorem admitted_get_list_full_original_parent_observed_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {before out : State} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=288) (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+7+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListDispatch (getTokenReturn stopped)) out middleWorld after tailEvents ∧
      GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result ∧
      Compatible (getListDispatch (getTokenReturn stopped)) middleWorld ∧
      (∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
        point.toNat<31744+((before.regs .sp).toNat-10) →
        (getListDispatch (getTokenReturn stopped)).memory point=before.memory point) := by
  have active : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨callAux,calledCount,callCost,callFrame,callTail⟩ :=
    admitted_until_cpu_choices_head (get_list_token_call_step code entry) active run
  change OutsideInterpreterWriteFrame before (getListTokenCall before) at callFrame
  change AdmittedBiosUntil Protected
    (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    calledCount (getListTokenCall before) out world after events at callTail
  have callStep : RuntimeCore.Step before (getListTokenCall before) :=
    ⟨callAux,get_list_token_call_step code entry callAux⟩
  have prepared := get_list_token_entry_resources rep.evaluation rep.symbols code entry forward
    cs es ss lower upper fields tableSeparate zero world
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getListTokenCall before) world world [] :=
    .cpu active callStep callFrame (.zero _ _)
  have calledCompatible := transport.cpu initial callStep callFrame
  have callRegs := get_list_token_call_registers before
  have calledStack : (getListTokenCall before).regs .sp=before.regs .sp-2 := callRegs.1
  obtain ⟨result,scanCount,returnedCount,stopped,middleWorld,scanEvents,tailEvents,
      tokenCost,eventOrder,computed,scanUntil,scanPrefix,tokenTail,tokenPost,
      nonempty,lastKey,trace,returnedStack,tokenFrame,returnedCompatible,returnArch,
      leftClass,rightClass,tokenPrefix⟩ :=
    admitted_token_entry_full_parent_observed_scan_return_complete_prefix (original := before)
      transport prepared.representation prepared.symbols prepared.code prepared.entry room
      prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero calledStack calledCompatible callTail
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    simpa only [prepared.pending] using computed
  have observed : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [rep.pending,←rep.environment] at machineObserved
    exact machineObserved
  have contextSame : tokenReaderContext (getListTokenCall before)=tokenReaderContext before := by
    unfold tokenReaderContext
    simp only [readByteReg,byteRegWord,byteRegHigh,callRegs.2.1 .bx (by decide)]
  have canonicalTrace : scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    unfold AssemblyReader.scanEvents
    rw [rep.environment,←contextSame]
    exact trace
  have tokenWhole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+5) before (getTokenReturn stopped) world middleWorld scanEvents := by
    simpa only [List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      callPrefix.append_prefix tokenPrefix
  have represented := assembly_reader_scan_return_original_world_rep rep observed tokenPost
    (admitted_prefix_actual_bios tokenWhole) canonicalTrace
  have returnedIp : (getTokenReturn stopped).ip=291 := tokenPost.returned.trans prepared.caller
  obtain ⟨remaining,dispatchCost,tail,dispatchPrefix,dispatchCode,frame,compatible⟩ :=
    admitted_get_list_dispatch_two_parent_suffix (original := before) transport tokenPost.code
      returnedIp returnedStack returnedCompatible tokenTail
  have branch := get_list_token_dispatch_post tokenPost rightClass frame dispatchCode
  have middleRep : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getListDispatch (getTokenReturn stopped)) middleWorld :=
    ⟨get_list_dispatch_eval_memory represented.evaluation frame,branch.symbols,branch.pending,represented.environment⟩
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have unchanged : loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=
        loadWord (getTokenReturn stopped) .ss offset := by
      simp only [loadWord,frame.memory,frame.segments]
    exact unchanged.trans (get_list_token_return_caller_word tokenPost entry ss lower upper above bound)
  have post : GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result :=
    ⟨middleRep,dispatchCode,branch.entry,branch.token,
      (congrFun frame.registers .sp).trans returnedStack,
      frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (callRegs.2.1 .bx (by decide))),caller⟩
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents := by
    simpa only [List.append_nil,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      tokenWhole.append_prefix dispatchPrefix
  have lowFrame : ∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
      point.toNat<31744+((before.regs .sp).toNat-10) →
      (getListDispatch (getTokenReturn stopped)).memory point=before.memory point := by
    intro point bootLow bootHigh below
    have calledProtection : TokenLowerProtected (getListTokenCall before) point := by
      refine ⟨bootLow,bootHigh,?_⟩
      rw [prepared.stackNat]
      omega
    have callFrame := get_list_token_call_byte_frame entry ss (by omega) upper
      (point := point) (Or.inl (by omega))
    exact (congrFun frame.memory point).trans ((tokenFrame point calledProtection).trans callFrame)
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,observed,canonicalTrace,whole,tail,post,compatible,lowFrame⟩

end SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft.admitted_get_list_full_original_parent_observed_prefix


namespace SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListFullObservedPrefixDraft FirmwareAdmittedReadTokenSparePostDraft

/- NONIMPORT / SOURCE_ONLY. Consume the actual full prefix; all scanner bounds
come from the original ListStack/ReaderResources indices. -/
theorem admitted_get_list_whole_resources_original_observed_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {before out : State}
    {budget limit count : Nat} {value : Ptr} {semanticEvents events : List BiosEvent}
    {world after : BiosWorld}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value semanticEvents budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (spare : ReaderSpareBytes before reader.finish limit)
    (limitFloor : limit<(before.regs .sp).toNat-budget)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+7+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListDispatch (getTokenReturn stopped)) out middleWorld after tailEvents ∧
      GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result ∧
      ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit ∧
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output ((getListDispatch (getTokenReturn stopped)).regs .sp).toNat budget ∧
      Compatible (getListDispatch (getTokenReturn stopped)) middleWorld := by
  have semantic := AssemblyReader.list_stack_semantics certificate
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      observed,trace,actualPrefix,tail,post,compatible,lowFrame⟩ :=
    admitted_get_list_full_original_parent_observed_prefix transport rep code entry room forward cs es ss
      input.lower input.upper input.fields input.table zero initial run
  have preserved : ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit :=
    read_token_return_original_spare_bytes spare post.segments rep.evaluation.heap.ds (by omega) lowFrame
  have continuation := AssemblyReader.reader_resources_scan (context := tokenReaderContext before)
    observed resources (Nat.le_refl budget)
  have currentResources : AssemblyReader.ReaderResources
      (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output ((getListDispatch (getTokenReturn stopped)).regs .sp).toNat budget := by
    simpa only [post.stack] using continuation
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
    observed,trace,actualPrefix,tail,post,preserved,currentResources,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft.admitted_get_list_whole_resources_original_observed_prefix


namespace SectorLisp.X86.FirmwareAdmittedGetListNilObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft

/-- The original SAME trace chooses XOR AF and returns through its actual RET. -/
theorem admitted_get_list_nil_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {original before out : State}
    {count limit : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (rep : AssemblyReaderRep reader before world) (spare : ReaderSpareBytes before reader.finish limit)
    (code : RuntimeCodeLoaded before) (entry : before.ip=371)
    (stack : before.regs .sp=original.regs .sp)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=2 ∧ world=after ∧ events=[] ∧
      ∃ auxiliary : Bool, out=getListNilReturn auxiliary before ∧
        ReaderProcedurePost reader reader before out after (.atom 0) ∧
        ReaderSpareBytes out reader.finish limit ∧ Compatible out after := by
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨auxiliary,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (get_list_site_step code .nilValue entry) active run
  change OutsideInterpreterWriteFrame before (getListNilValue auxiliary before) at firstFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    firstCount (getListNilValue auxiliary before) out world after events at firstTail
  have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary before) := code
  have nextEntry : (getListNilValue auxiliary before).ip=373 := by
    change before.ip+2=373
    rw [entry]
    rfl
  have nextSp : (getListNilValue auxiliary before).regs .sp=before.regs .sp := rfl
  have nextActive : ¬(original.regs .sp).toNat<((getListNilValue auxiliary before).regs .sp).toNat := by
    rw [nextSp]
    exact active
  have secondFixed : ∀ retAux, RuntimeCore.stepWithAuxiliary retAux (getListNilValue auxiliary before)=
      some (getListNilReturn auxiliary before) := by
    intro retAux
    have fixed : RuntimeCore.execute retAux (getListSiteInstruction .nilReturn) 1
        (getListNilValue auxiliary before)=getListNilReturn auxiliary before := rfl
    simpa only [getListSiteLength,fixed] using get_list_site_step nextCode .nilReturn nextEntry retAux
  obtain ⟨retAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head secondFixed nextActive firstTail
  have firstStep : RuntimeCore.Step before (getListNilValue auxiliary before) :=
    ⟨auxiliary,get_list_site_step code .nilValue entry auxiliary⟩
  have secondStep : RuntimeCore.Step (getListNilValue auxiliary before) (getListNilReturn auxiliary before) :=
    ⟨retAux,secondFixed retAux⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (getListNilReturn auxiliary before) world world [] :=
    .cpu active firstStep firstFrame (.cpu nextActive secondStep secondFrame (.zero _ _))
  have compatible := actualPrefix.compatible transport initial
  have originalPost := get_list_nil_reader_spare_return rep spare code entry auxiliary
  have full := get_list_nil_return_execution rep.evaluation code entry world auxiliary
  have stopped : (original.regs .sp).toNat<((getListNilReturn auxiliary before).regs .sp).toNat := by
    have number := congrArg BitVec.toNat full.2.2.frame.stack
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two] at number
    rw [stack] at number
    rw [stack] at upper
    omega
  cases tail with
  | done endpoint =>
    exact ⟨by omega,rfl,rfl,auxiliary,rfl,originalPost.2.2.1,originalPost.2.2.2,compatible⟩
  | cpu stillActive step frame rest => exact False.elim (stillActive stopped)
  | service stillActive call rest => exact False.elim (stillActive stopped)

end SectorLisp.X86.FirmwareAdmittedGetListNilObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListNilObservedDraft.admitted_get_list_nil_original_parent_return


namespace SectorLisp.X86.FirmwareAdmittedGetListClosingObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListResourceObservedPrefixDraft FirmwareAdmittedGetListNilObservedDraft

/- NONIMPORT / SOURCE_ONLY. Original ListStack.nil supplies the semantic
closing token; the actual SAME scan independently computes it. No FirstReturn
construction is inverted and no chosen scanner result is an input. -/
theorem admitted_get_list_closing_original_whole_resource_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {before out : State}
    {budget limit count : Nat} {semanticEvents events : List BiosEvent} {world after : BiosWorld}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output (.atom 0) semanticEvents budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount stopped auxiliary,
      count=scanCount+9 ∧ events=semanticEvents ∧
      out=getListNilReturn auxiliary (getListDispatch (getTokenReturn stopped)) ∧
      ReaderProcedurePost reader output before out after (.atom 0) ∧
      ReaderSpareBytes out output.finish limit ∧ Compatible out after := by
  obtain ⟨expected,expectedObserved,closing,outputSame,eventSame⟩ :=
    AssemblyReader.read_list_nil_exact (AssemblyReader.list_stack_semantics certificate)
  obtain ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      observed,trace,actualPrefix,tail,pre,preserved,currentResources,middleCompatible⟩ :=
    admitted_get_list_whole_resources_original_observed_prefix transport certificate whole.resources
      spare whole.names.limitFloor rep code entry forward cs es ss zero initial run
  have resultSame : result=expected := Option.some.inj (observed.symm.trans expectedObserved)
  subst result
  have nilEntry : (getListDispatch (getTokenReturn stopped)).ip=371 := by
    simpa [closing] using pre.entry
  have middleUpper : ((getListDispatch (getTokenReturn stopped)).regs .sp).toNat+1<32768 := by
    rw [pre.stack]
    exact whole.resources.stackUpper
  have scanSpare : ReaderSpareBytes (getListDispatch (getTokenReturn stopped))
      (AssemblyReader.scanState (tokenReaderContext before) reader expected).finish limit := preserved
  obtain ⟨nilCount,nilWorld,nilEvents,auxiliary,endpoint,nilPost,nilSpare,compatible⟩ :=
    admitted_get_list_nil_original_parent_return (original := before) transport pre.representation
      scanSpare pre.code nilEntry pre.stack middleUpper middleCompatible tail
  have common := get_list_reader_prefix_return_transport pre nilPost whole.resources.stackUpper
  rw [←outputSame] at common nilSpare
  have eventSameActual : events=semanticEvents := by
    rw [nilEvents,List.append_nil,trace,←eventSame] at eventOrder
    exact eventOrder
  exact ⟨expected,scanCount,stopped,auxiliary,by omega,eventSameActual,endpoint,common,nilSpare,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListClosingObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListClosingObservedDraft.admitted_get_list_closing_original_whole_resource_parent_return


namespace SectorLisp.X86.FirmwareAdmittedReaderObservedGoalsDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / auxiliary contracts, not replacements for the original eight
evaluator goals. Each retains all six original reader conclusions and adds
initial/final Compatible for the SAME trace. No implementation or mutual
closure is asserted by these induction motives. -/
def AdmittedReaderReadObservedGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop) (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 182 →
    Compatible before world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next result ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents ∧ Compatible actual next

def AdmittedReaderObjectObservedGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop) (token : List Byte) (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (value : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderObjectMachineEntry input before world token →
    Compatible before world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next value ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents ∧ Compatible actual next

def AdmittedReaderListObservedGoal (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop) (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (value : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 288 →
    Compatible before world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next value ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents ∧ Compatible actual next

end SectorLisp.X86.FirmwareAdmittedReaderObservedGoalsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderObservedGoalsDraft.AdmittedReaderReadObservedGoal
#print axioms SectorLisp.X86.FirmwareAdmittedReaderObservedGoalsDraft.AdmittedReaderObjectObservedGoal
#print axioms SectorLisp.X86.FirmwareAdmittedReaderObservedGoalsDraft.AdmittedReaderListObservedGoal


namespace SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedCpuChoicesHeadDraft
open FirmwareAdmittedReaderObservedGoalsDraft

/- The complete SAME ObjectObserved IH is explicit and remains to be discharged
by reader semantic mutual induction. No head endpoint or successful trace is input. -/
theorem admitted_get_list_head_original_parent_observed_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents events : List BiosEvent}
    {headBudget tailBudget limit count : Nat} {original before out : State} {world after : BiosWorld}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token reader headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (pre : ReaderMachineEntry reader before world 295)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (stack : before.regs .sp=original.regs .sp)
    (headIH : AdmittedReaderObjectObservedGoal Compatible Protected token reader headState
      limit headBudget head headEvents)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ childCount remaining returned next childEvents remainingEvents,
      count=1+childCount+remaining ∧ events=childEvents++remainingEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (1+childCount) before returned world next childEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned out next after remainingEvents ∧
      GetListObjectEntryPost reader.eval before (getListObjectCall before)
        (32768+4*reader.eval.data.next) token reader.records reader.finish world ∧
      ReaderProcedurePost reader headState (getListObjectCall before) returned next head ∧
      ReaderSpareBytes returned headState.finish limit ∧ childEvents=headEvents ∧
      next=headState.eval.world ∧ Compatible returned next := by
  obtain ⟨calledPost,calledRep,calledWhole,calledSpare,calledClassification,calledDestination⟩ :=
    get_list_whole_head_entry headCertificate tailCertificate whole spare pre.representation
      tokenRep classification destination pre.code pre.entry pre.cs pre.ss
  have calledPre : ReaderObjectMachineEntry reader (getListObjectCall before) world token :=
    ⟨⟨calledRep,calledPost.code,calledPost.entry,
        (congrArg (fun flags => flags.direction) calledPost.flags).trans pre.forward,
        (congrFun calledPost.segments .cs).trans pre.cs,
        (congrFun calledPost.segments .es).trans pre.es,
        (congrFun calledPost.segments .ss).trans pre.ss,
        (calledPost.registers .bx (by decide)).trans pre.bx⟩,
      calledPost.tokenRep,calledDestination,calledClassification,sourceRoom⟩
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨callAux,callCount,callCost,callFrame,callTail⟩ :=
    admitted_until_cpu_choices_head (get_list_object_call_step pre.code pre.entry) active run
  change OutsideInterpreterWriteFrame before (getListObjectCall before) at callFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    callCount (getListObjectCall before) out world after events at callTail
  have callStep : RuntimeCore.Step before (getListObjectCall before) :=
    ⟨callAux,get_list_object_call_step pre.code pre.entry callAux⟩
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getListObjectCall before) world world [] :=
    .cpu active callStep callFrame (.zero _ _)
  have calledCompatible := transport.cpu initial callStep callFrame
  have ceilings : ((getListObjectCall before).regs .sp).toNat≤(original.regs .sp).toNat := by
    rw [calledPost.stackNat,stack]
    omega
  obtain ⟨childCount,remaining,returned,next,childEvents,remainingEvents,childCost,eventOrder,
      childRun,childPrefix,parentTail,returnedCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport calledCompatible callTail
  obtain ⟨post,returnedSpare,childTrace,nextWorld,childArchitecture,childBios,compatible⟩ :=
    headIH (getListObjectCall before) world calledWhole calledSpare calledPre calledCompatible
      childCount returned next childEvents childRun
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (1+childCount) before returned world next childEvents := by
    simpa only [List.nil_append] using callPrefix.append_prefix childPrefix
  exact ⟨childCount,remaining,returned,next,childEvents,remainingEvents,
    by omega,eventOrder,actualPrefix,parentTail,calledPost,post,returnedSpare,childTrace,nextWorld,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft.admitted_get_list_head_original_parent_observed_return


namespace SectorLisp.X86.FirmwareAdmittedGetListTailObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/-- Real PUSH298/CALL299 on the original SAME parent trace. Both frames come
from those actual CPU edges, not from a supplied write-frame oracle. -/
theorem admitted_get_list_tail_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=298)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (stack : before.regs .sp=original.regs .sp) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListTailCall before) out world after events ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (getListTailCall before) world world [] ∧
      Compatible (getListTailCall before) world := by
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  have firstCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some (getListSaveHead before) := by
    intro auxiliary
    exact get_list_site_step code .saveHead entry auxiliary
  obtain ⟨pushAux,pushCount,pushCost,pushFrame,pushTail⟩ :=
    admitted_until_cpu_choices_head firstCert active run
  have savedLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode : RuntimeCodeLoaded (getListSaveHead before) :=
    push_runtime_loaded code savedLayout (.reg .ax) 1
  have savedEntry : (getListSaveHead before).ip=299 := by
    change before.ip+1=299
    rw [entry]
    rfl
  have savedNat : ((getListSaveHead before).regs .sp).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have savedActive : ¬(original.regs .sp).toNat<((getListSaveHead before).regs .sp).toNat := by
    rw [savedNat]
    rw [stack]
    omega
  have secondCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (getListSaveHead before)=
      some (getListTailCall before) := by
    intro auxiliary
    exact get_list_site_step savedCode .tailCall savedEntry auxiliary
  obtain ⟨callAux,remaining,callCost,callFrame,tail⟩ :=
    admitted_until_cpu_choices_head secondCert savedActive pushTail
  have pushStep : RuntimeCore.Step before (getListSaveHead before) := ⟨pushAux,firstCert pushAux⟩
  have callStep : RuntimeCore.Step (getListSaveHead before) (getListTailCall before) := ⟨callAux,secondCert callAux⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (getListTailCall before) world world [] :=
    .cpu active pushStep pushFrame (.cpu savedActive callStep callFrame (.zero _ _))
  exact ⟨remaining,by omega,tail,actualPrefix,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedGetListTailObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTailObservedDraft.admitted_get_list_tail_two_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedGetListTailObservedDraft
open FirmwareAdmittedReaderObservedGoalsDraft

/-- An actual head IH post and original whole resources derive the tail entry;
the SAME parent trace supplies its actual tail cut. No tail result is an input. -/
theorem admitted_get_list_tail_original_parent_observed_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents events : List BiosEvent}
    {headBudget tailBudget limit count : Nat} {original before called headReturn out : State}
    {world headWorld after : BiosWorld}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token reader headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (pre : ReaderMachineEntry reader before world 295)
    (calledPost : GetListObjectEntryPost reader.eval before called
      (32768+4*reader.eval.data.next) token reader.records reader.finish world)
    (headPost : ReaderProcedurePost reader headState called headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (stack : before.regs .sp=original.regs .sp)
    (tailIH : AdmittedReaderListObservedGoal Compatible Protected headState tailState
      limit tailBudget tail tailEvents)
    (initial : Compatible headReturn headWorld)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count headReturn out headWorld after events) :
    ∃ childCount remaining returned next childEvents remainingEvents,
      count=2+childCount+remaining ∧ events=childEvents++remainingEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (2+childCount) headReturn returned headWorld next childEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned out next after remainingEvents ∧
      GetListTailEntryPost headState.eval headReturn (getListTailCall headReturn)
        head headState.records headState.finish headWorld ∧
      ReaderProcedurePost headState tailState (getListTailCall headReturn) returned next tail ∧
      ReaderSpareBytes returned tailState.finish limit ∧ childEvents=tailEvents ∧
      next=tailState.eval.world ∧ Compatible returned next := by
  have bridge := get_list_head_return_bridge calledPost headPost
  obtain ⟨tailPost,tailRep,tailWhole,tailSpare⟩ := get_list_whole_tail_entry
    headCertificate tailCertificate whole calledPost headPost headSpare
    pre.forward pre.cs pre.es pre.ss pre.bx
  have tailPre : ReaderMachineEntry headState (getListTailCall headReturn) headWorld 288 :=
    ⟨tailRep,tailPost.code,tailPost.entry,tailPost.forward,tailPost.cs,tailPost.es,tailPost.ss,
      (tailPost.registers .bx (by decide)).trans (bridge.bx.trans pre.bx)⟩
  have headStack : headReturn.regs .sp=original.regs .sp := bridge.stack.trans stack
  have lower : 516≤(headReturn.regs .sp).toNat := by
    have room := whole.resources.stackRoom
    have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
    rw [bridge.stack]
    omega
  have upper : (headReturn.regs .sp).toNat+1<32768 := by
    rw [bridge.stack]
    exact whole.resources.stackUpper
  obtain ⟨callCount,callCost,callTail,callPrefix,calledCompatible⟩ :=
    admitted_get_list_tail_two_parent_suffix (original := original) transport bridge.code bridge.entry
      ((congrFun bridge.segments .cs).trans pre.cs) ((congrFun bridge.segments .ss).trans pre.ss)
      lower upper headStack initial run
  have ceilings : ((getListTailCall headReturn).regs .sp).toNat≤(original.regs .sp).toNat := by
    rw [tailPost.stackNat,headStack]
    omega
  obtain ⟨childCount,remaining,returned,next,childEvents,remainingEvents,childCost,eventOrder,
      childRun,childPrefix,parentTail,returnedCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport calledCompatible callTail
  obtain ⟨post,returnedSpare,childTrace,nextWorld,childArchitecture,childBios,compatible⟩ :=
    tailIH (getListTailCall headReturn) headWorld tailWhole tailSpare tailPre calledCompatible
      childCount returned next childEvents childRun
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (2+childCount) headReturn returned headWorld next childEvents := by
    simpa only [List.nil_append] using callPrefix.append_prefix childPrefix
  exact ⟨childCount,remaining,returned,next,childEvents,remainingEvents,
    by omega,eventOrder,actualPrefix,parentTail,tailPost,post,returnedSpare,childTrace,nextWorld,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft.admitted_get_list_tail_original_parent_observed_return


namespace SectorLisp.X86.FirmwareAdmittedGetListConsObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedFullCpuHeadDraft

/-- The actual JMP302 edge and deterministic seven-CPU Cons prefix consume
the original SAME parent trace. No observed endpoint or count is supplied. -/
theorem admitted_get_list_cons_eight_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {head tail : Ptr}
    {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (savedHead : loadWord before .ss (before.regs .sp)=encodePtr head)
    (tailWord : before.regs .ax=encodePtr tail)
    (headBound : PtrInHeap semantic.data.next head) (tailBound : PtrInHeap semantic.data.next tail)
    (code : RuntimeCodeLoaded before) (entry : before.ip=302) (capacity : semantic.data.next+1<8192)
    (bx : before.regs .bx=2) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (stack : (before.regs .sp).toNat+2=(original.regs .sp).toNat)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=8 ∧ world=after ∧ events=[] ∧ out=getListCons before ∧
      GetListConsPost semantic before out head tail ∧ Compatible out after := by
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
  have firstCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some (getListJoin before) := by
    intro auxiliary
    have fixed : RuntimeCore.execute auxiliary (getListSiteInstruction .join) 2 before=getListJoin before := by
      have displacement : signedByte 191=BitVec.ofNat 16 65471 := by decide
      simp only [getListSiteInstruction,RuntimeCore.execute,displacement,getListJoin]
    simpa only [getListSiteLength,fixed] using get_list_site_step code .join entry auxiliary
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head firstCert active run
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
  obtain ⟨genuine,fullSeven,archSeven,sevenPost⟩ :=
    FirmwareAdmittedEvlisConsDraft.admitted_evlis_cons_seven_first_return
      (Protected := Protected) (semantic := semantic) (before := getListJoin before)
      (headValue := head) (tailValues := tail) world joinedRep joinedHead joinedTail headBound tailBound
      joinedCode joinedEntry capacity joinedBx joinedCs joinedSs joinedLower joinedUpper
  have included : ∀ current : State, (original.regs .sp).toNat<(current.regs .sp).toNat →
      ((getListJoin before).regs .sp).toNat+2<(current.regs .sp).toNat := by
    intro current hit
    change (before.regs .sp).toNat+2<(current.regs .sp).toNat
    rw [stack]
    exact hit
  have sevenPrefix := admitted_child_until_parent_prefix included genuine
  obtain ⟨remaining,sevenCost,tailRun⟩ := admitted_full_prefix_suffix fullSeven sevenPrefix firstTail
  have firstStep : RuntimeCore.Step before (getListJoin before) := ⟨firstAux,firstCert firstAux⟩
  have firstPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getListJoin before) world world [] := .cpu active firstStep firstFrame (.zero _ _)
  have compatible := (firstPrefix.append_prefix sevenPrefix).compatible transport initial
  have originalPost := get_list_cons_execution rep savedHead tailWord headBound tailBound code entry capacity
    bx cs ss lower upper world
  have crossed : (original.regs .sp).toNat<((getListCons before).regs .sp).toNat := by
    have number := congrArg BitVec.toNat originalPost.2.2.1.stack
    have four : (4 : Word).toNat=4 := by decide
    simp only [BitVec.toNat_add,four] at number
    omega
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (getListCons before) out world after events at tailRun
  cases tailRun with
  | done endpoint =>
    exact ⟨by omega,rfl,rfl,rfl,originalPost.2.2.1,compatible⟩
  | cpu stillActive step frame rest => exact False.elim (stillActive crossed)
  | service stillActive call rest => exact False.elim (stillActive crossed)

end SectorLisp.X86.FirmwareAdmittedGetListConsObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListConsObservedDraft.admitted_get_list_cons_eight_original_parent_return


namespace SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedCpuChoicesHeadDraft
open FirmwareAdmittedReaderObservedGoalsDraft

/- The complete SAME ObjectObserved IH is explicit and remains to be discharged
by reader semantic mutual induction. No head endpoint or successful trace is input. -/
theorem admitted_get_list_head_original_parent_observed_return_with_child_bios
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents events : List BiosEvent}
    {headBudget tailBudget limit count : Nat} {original before out : State} {world after : BiosWorld}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token reader headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (pre : ReaderMachineEntry reader before world 295)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (stack : before.regs .sp=original.regs .sp)
    (headIH : AdmittedReaderObjectObservedGoal Compatible Protected token reader headState
      limit headBudget head headEvents)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ childCount remaining returned next childEvents remainingEvents,
      count=1+childCount+remaining ∧ events=childEvents++remainingEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (1+childCount) before returned world next childEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned out next after remainingEvents ∧
      GetListObjectEntryPost reader.eval before (getListObjectCall before)
        (32768+4*reader.eval.data.next) token reader.records reader.finish world ∧
      ReaderProcedurePost reader headState (getListObjectCall before) returned next head ∧
      ReaderSpareBytes returned headState.finish limit ∧ childEvents=headEvents ∧
      next=headState.eval.world ∧
      BiosExecution childCount (getListObjectCall before) returned world next childEvents ∧ Compatible returned next := by
  obtain ⟨calledPost,calledRep,calledWhole,calledSpare,calledClassification,calledDestination⟩ :=
    get_list_whole_head_entry headCertificate tailCertificate whole spare pre.representation
      tokenRep classification destination pre.code pre.entry pre.cs pre.ss
  have calledPre : ReaderObjectMachineEntry reader (getListObjectCall before) world token :=
    ⟨⟨calledRep,calledPost.code,calledPost.entry,
        (congrArg (fun flags => flags.direction) calledPost.flags).trans pre.forward,
        (congrFun calledPost.segments .cs).trans pre.cs,
        (congrFun calledPost.segments .es).trans pre.es,
        (congrFun calledPost.segments .ss).trans pre.ss,
        (calledPost.registers .bx (by decide)).trans pre.bx⟩,
      calledPost.tokenRep,calledDestination,calledClassification,sourceRoom⟩
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨callAux,callCount,callCost,callFrame,callTail⟩ :=
    admitted_until_cpu_choices_head (get_list_object_call_step pre.code pre.entry) active run
  change OutsideInterpreterWriteFrame before (getListObjectCall before) at callFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    callCount (getListObjectCall before) out world after events at callTail
  have callStep : RuntimeCore.Step before (getListObjectCall before) :=
    ⟨callAux,get_list_object_call_step pre.code pre.entry callAux⟩
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getListObjectCall before) world world [] :=
    .cpu active callStep callFrame (.zero _ _)
  have calledCompatible := transport.cpu initial callStep callFrame
  have ceilings : ((getListObjectCall before).regs .sp).toNat≤(original.regs .sp).toNat := by
    rw [calledPost.stackNat,stack]
    omega
  obtain ⟨childCount,remaining,returned,next,childEvents,remainingEvents,childCost,eventOrder,
      childRun,childPrefix,parentTail,returnedCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport calledCompatible callTail
  obtain ⟨post,returnedSpare,childTrace,nextWorld,childArchitecture,childBios,compatible⟩ :=
    headIH (getListObjectCall before) world calledWhole calledSpare calledPre calledCompatible
      childCount returned next childEvents childRun
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (1+childCount) before returned world next childEvents := by
    simpa only [List.nil_append] using callPrefix.append_prefix childPrefix
  exact ⟨childCount,remaining,returned,next,childEvents,remainingEvents,
    by omega,eventOrder,actualPrefix,parentTail,calledPost,post,returnedSpare,childTrace,nextWorld,childBios,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListHeadObservedDraft.admitted_get_list_head_original_parent_observed_return_with_child_bios


namespace SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedSpCutDraft FirmwareAdmittedGetListTailObservedDraft
open FirmwareAdmittedReaderObservedGoalsDraft

/-- An actual head IH post and original whole resources derive the tail entry;
the SAME parent trace supplies its actual tail cut. No tail result is an input. -/
theorem admitted_get_list_tail_original_parent_observed_return_with_child_bios
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents events : List BiosEvent}
    {headBudget tailBudget limit count : Nat} {original before called headReturn out : State}
    {world headWorld after : BiosWorld}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token reader headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (pre : ReaderMachineEntry reader before world 295)
    (calledPost : GetListObjectEntryPost reader.eval before called
      (32768+4*reader.eval.data.next) token reader.records reader.finish world)
    (headPost : ReaderProcedurePost reader headState called headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (stack : before.regs .sp=original.regs .sp)
    (tailIH : AdmittedReaderListObservedGoal Compatible Protected headState tailState
      limit tailBudget tail tailEvents)
    (initial : Compatible headReturn headWorld)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count headReturn out headWorld after events) :
    ∃ childCount remaining returned next childEvents remainingEvents,
      count=2+childCount+remaining ∧ events=childEvents++remainingEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (2+childCount) headReturn returned headWorld next childEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned out next after remainingEvents ∧
      GetListTailEntryPost headState.eval headReturn (getListTailCall headReturn)
        head headState.records headState.finish headWorld ∧
      ReaderProcedurePost headState tailState (getListTailCall headReturn) returned next tail ∧
      ReaderSpareBytes returned tailState.finish limit ∧ childEvents=tailEvents ∧
      next=tailState.eval.world ∧
      BiosExecution childCount (getListTailCall headReturn) returned headWorld next childEvents ∧ Compatible returned next := by
  have bridge := get_list_head_return_bridge calledPost headPost
  obtain ⟨tailPost,tailRep,tailWhole,tailSpare⟩ := get_list_whole_tail_entry
    headCertificate tailCertificate whole calledPost headPost headSpare
    pre.forward pre.cs pre.es pre.ss pre.bx
  have tailPre : ReaderMachineEntry headState (getListTailCall headReturn) headWorld 288 :=
    ⟨tailRep,tailPost.code,tailPost.entry,tailPost.forward,tailPost.cs,tailPost.es,tailPost.ss,
      (tailPost.registers .bx (by decide)).trans (bridge.bx.trans pre.bx)⟩
  have headStack : headReturn.regs .sp=original.regs .sp := bridge.stack.trans stack
  have lower : 516≤(headReturn.regs .sp).toNat := by
    have room := whole.resources.stackRoom
    have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
    rw [bridge.stack]
    omega
  have upper : (headReturn.regs .sp).toNat+1<32768 := by
    rw [bridge.stack]
    exact whole.resources.stackUpper
  obtain ⟨callCount,callCost,callTail,callPrefix,calledCompatible⟩ :=
    admitted_get_list_tail_two_parent_suffix (original := original) transport bridge.code bridge.entry
      ((congrFun bridge.segments .cs).trans pre.cs) ((congrFun bridge.segments .ss).trans pre.ss)
      lower upper headStack initial run
  have ceilings : ((getListTailCall headReturn).regs .sp).toNat≤(original.regs .sp).toNat := by
    rw [tailPost.stackNat,headStack]
    omega
  obtain ⟨childCount,remaining,returned,next,childEvents,remainingEvents,childCost,eventOrder,
      childRun,childPrefix,parentTail,returnedCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport calledCompatible callTail
  obtain ⟨post,returnedSpare,childTrace,nextWorld,childArchitecture,childBios,compatible⟩ :=
    tailIH (getListTailCall headReturn) headWorld tailWhole tailSpare tailPre calledCompatible
      childCount returned next childEvents childRun
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (2+childCount) headReturn returned headWorld next childEvents := by
    simpa only [List.nil_append] using callPrefix.append_prefix childPrefix
  exact ⟨childCount,remaining,returned,next,childEvents,remainingEvents,
    by omega,eventOrder,actualPrefix,parentTail,tailPost,post,returnedSpare,childTrace,nextWorld,childBios,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListTailChildObservedDraft.admitted_get_list_tail_original_parent_observed_return_with_child_bios


namespace SectorLisp.X86.FirmwareAdmittedGetListConsWholeObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedGetListHeadObservedDraft
open FirmwareAdmittedGetListTailChildObservedDraft FirmwareAdmittedGetListConsObservedDraft

/-- Both original SAME child IHs are consumed on actual first-SP cuts. Final
Cons consumes the original parent suffix; the pure calibration runs only after
all actual returns and preserves the full original reader post and spare RAM. -/
theorem admitted_get_list_cons_original_whole_observed
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents events : List BiosEvent}
    {headBudget tailBudget limit count : Nat} {before out : State} {world after : BiosWorld}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token reader headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (pre : ReaderMachineEntry reader before world 295)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (headIH : AdmittedReaderObjectObservedGoal Compatible Protected token reader headState
      limit headBudget head headEvents)
    (tailIH : AdmittedReaderListObservedGoal Compatible Protected headState tailState
      limit tailBudget tail tailEvents)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ReaderProcedurePost reader (AssemblyReader.allocState tailState head tail) before out after (.cell tailState.eval.data.next) ∧
    ReaderSpareBytes out (AssemblyReader.allocState tailState head tail).finish limit ∧
    events=headEvents++tailEvents ∧ after=tailState.eval.world ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧ Compatible out after := by
  obtain ⟨headCount,headRemaining,headReturn,headWorld,actualHeadEvents,afterHeadEvents,
      headCost,headOrder,headPrefix,headTail,calledPost,headPost,headSpare,headTrace,headWorldEq,headBios,headCompatible⟩ :=
    admitted_get_list_head_original_parent_observed_return_with_child_bios (original := before)
      transport headCertificate tailCertificate whole spare pre tokenRep classification destination sourceRoom
      rfl headIH initial run
  obtain ⟨tailCount,tailRemaining,tailReturn,tailWorld,actualTailEvents,afterTailEvents,
      tailCost,tailOrder,tailPrefix,tailTail,tailEntry,tailPost,tailSpare,tailTrace,tailWorldEq,tailBios,tailCompatible⟩ :=
    admitted_get_list_tail_original_parent_observed_return_with_child_bios (original := before)
      transport headCertificate tailCertificate whole pre calledPost headPost headSpare rfl tailIH headCompatible headTail
  have headFrame := get_list_head_return_bridge calledPost headPost
  have headUpper : (headReturn.regs .sp).toNat+1<32768 := by
    rw [headFrame.stack]
    exact whole.resources.stackUpper
  have tailFrame := get_list_tail_procedure_bridge tailEntry
    (AssemblyReader.list_stack_semantics tailCertificate) tailPost headUpper
  have headLower : 4≤(headReturn.regs .sp).toNat := by
    have bound := tailEntry.lower
    rw [tailEntry.stackNat] at bound
    omega
  have tailStack : (tailReturn.regs .sp).toNat=(headReturn.regs .sp).toNat-2 := by
    rw [tailFrame.stack]
    exact word_decrement_toNat _ 2 (by omega)
  have consLower : 512≤(tailReturn.regs .sp).toNat := by
    have bound := tailEntry.lower
    rw [tailEntry.stackNat] at bound
    rw [tailStack]
    omega
  have consUpper : (tailReturn.regs .sp).toNat+3<32768 := by rw [tailStack]; omega
  have parentStack : (tailReturn.regs .sp).toNat+2=(before.regs .sp).toNat := by
    have originalLower : 4≤(before.regs .sp).toNat := by
      simpa only [headFrame.stack] using headLower
    rw [tailStack,headFrame.stack]
    omega
  obtain ⟨consCount,consWorld,consEvents,endpoint,consPost,compatible⟩ :=
    admitted_get_list_cons_eight_original_parent_return (original := before) transport
      tailFrame.representation.evaluation tailFrame.savedHead tailFrame.tailWord tailFrame.headBound tailFrame.tailBound
      tailFrame.code tailFrame.entry whole.resources.heap
      (tailFrame.bx.trans (headFrame.bx.trans pre.bx)) tailFrame.cs tailFrame.ss
      consLower consUpper parentStack tailCompatible tailTail
  rw [headTrace] at headBios
  rw [tailTrace] at tailBios
  have calibration := get_list_cons_whole_execution pre.representation tokenRep pre.code pre.entry (by omega)
    headCertificate tailCertificate whole headBios headPost headSpare tailBios tailPost tailSpare
    pre.forward pre.cs pre.es pre.ss pre.bx
  have finalPost : ReaderProcedurePost reader (AssemblyReader.allocState tailState head tail)
      before out after (.cell tailState.eval.data.next) := by
    rw [endpoint,←consWorld]
    exact calibration.2.2.1
  have finalSpare : ReaderSpareBytes out (AssemblyReader.allocState tailState head tail).finish limit := by
    rw [endpoint]
    exact calibration.2.2.2
  have eventSound : events=headEvents++tailEvents := by
    rw [tailOrder,consEvents,List.append_nil,headTrace,tailTrace] at headOrder
    exact headOrder
  have worldSound : after=tailState.eval.world := consWorld.symm.trans tailWorldEq
  have models := admitted_until_actual_models run
  exact ⟨finalPost,finalSpare,eventSound,worldSound,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListConsWholeObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListConsWholeObservedDraft.admitted_get_list_cons_original_whole_observed
