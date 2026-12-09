import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.GetTokenLoopLowerFrame

namespace SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. TEST retains its actual auxiliary choice. The
   all-choice certificate is a real fetched CPU step, not an endpoint oracle. -/

/-- Extract the original CPU auxiliary choice and SAME admitted suffix.
Unlike deterministic FullCore inversion, the successor may depend on TEST's
actual AF. Every count, world, event and original outside frame is preserved. -/
theorem admitted_until_cpu_choices_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {next : Bool → State}
    (instruction : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some (next auxiliary))
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+1 ∧
      OutsideInterpreterWriteFrame before (next auxiliary) ∧
      AdmittedBiosUntil Protected halt remaining (next auxiliary) out world after events := by
  have original := instruction false
  cases recognized : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at original
  | some pair =>
    rcases pair with ⟨operation,length⟩
    cases run with
    | done stopped => exact False.elim (active stopped)
    | cpu originalActive first frame tail =>
      obtain ⟨auxiliary,transition⟩ := first
      have same := Option.some.inj (transition.symm.trans (instruction auxiliary))
      rw [same] at frame tail
      exact ⟨auxiliary,_,rfl,frame,tail⟩
    | service originalActive call tail =>
      cases call with
      | run layout decoded valid body service vectorMatches abi frame =>
        have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
        cases same

end SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head

namespace SectorLisp.X86.FirmwareAdmittedTokenCpuObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The native GetToken certificate
excludes the service constructor. Every auxiliary, outside frame and suffix
is extracted from the SAME trace; compatibility follows its actual CPU edge. -/
theorem admitted_token_until_cpu_head_compatible
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : GetTokenSite)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset site))
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before
        (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) before) ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) before)
        out world after events ∧
      Compatible (RuntimeCore.execute auxiliary (getTokenSiteInstruction site)
        (getTokenSiteLength site) before) world := by
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ :=
    admitted_until_cpu_choices_head (get_token_site_step code site entry) active run
  exact ⟨auxiliary,remaining,cost,frame,tail,
    transport.cpu initial ⟨auxiliary,get_token_site_step code site entry auxiliary⟩ frame⟩

end SectorLisp.X86.FirmwareAdmittedTokenCpuObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenCpuObservedDraft.admitted_token_until_cpu_head_compatible

namespace SectorLisp.X86.FirmwareAdmittedTokenParentDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft

/- SOURCE_ONLY / UNCOMPILED. This begins the actual parent scanner cut:
MOV88/CMP90/JBE92 retain both natural-parent and IP118 guarded prefixes,
while the original natural-parent Until suffix is consumed directly. -/
theorem admitted_token_parent_dispatch_three
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {scratch finish allowance count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {world after : BiosWorld} {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenLoopSkip before) out world after events ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        3 before (getTokenLoopSkip before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        3 before (getTokenLoopSkip before) world world [] ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧
      GetTokenLoopDispatchPost before (getTokenLoopSkip before) ∧
      Compatible (getTokenLoopSkip before) world := by
  have code := ready.code
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := ready.upper
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have lookIp : (getTokenLoopLook before).ip=90 := by
    change before.ip+2=90
    rw [entry]
    rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by
    change (getTokenLoopLook before).ip+2=92
    rw [lookIp]
    rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  have lookSp : (getTokenLoopLook before).regs .sp=before.regs .sp := rfl
  have compareSp : (getTokenLoopSpace before).regs .sp=before.regs .sp := rfl
  have lookActive : ¬(original.regs .sp).toNat<((getTokenLoopLook before).regs .sp).toNat := by
    rw [lookSp]
    exact active
  have compareActive : ¬(original.regs .sp).toNat<((getTokenLoopSpace before).regs .sp).toNat := by
    rw [compareSp]
    exact active
  obtain ⟨a0,n0,c0,f0,t0,k0⟩ := admitted_token_until_cpu_head_compatible
    transport code .look entry active initial run
  have fix0 : RuntimeCore.execute a0 (getTokenSiteInstruction .look) 2 before=getTokenLoopLook before := rfl
  simp only [getTokenSiteLength] at f0 t0 k0
  rw [fix0] at f0 t0 k0
  obtain ⟨a1,n1,c1,f1,t1,k1⟩ := admitted_token_until_cpu_head_compatible
    transport lookCode .space lookIp lookActive k0 t0
  have fix1 : RuntimeCore.execute a1 (getTokenSiteInstruction .space) 2
      (getTokenLoopLook before)=getTokenLoopSpace before := rfl
  simp only [getTokenSiteLength] at f1 t1 k1
  rw [fix1] at f1 t1 k1
  obtain ⟨a2,remaining,c2,f2,tail,compatible⟩ := admitted_token_until_cpu_head_compatible
    transport compareCode .skip compareIp compareActive k1 t1
  have fix2 : RuntimeCore.execute a2 (getTokenSiteInstruction .skip) 2
      (getTokenLoopSpace before)=getTokenLoopSkip before := rfl
  simp only [getTokenSiteLength] at f2 tail compatible
  rw [fix2] at f2 tail compatible
  have s0 : RuntimeCore.Step before (getTokenLoopLook before) :=
    ⟨a0,get_token_site_step code .look entry a0⟩
  have s1 : RuntimeCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    ⟨a1,get_token_site_step lookCode .space lookIp a1⟩
  have s2 : RuntimeCore.Step (getTokenLoopSpace before) (getTokenLoopSkip before) :=
    ⟨a2,get_token_site_step compareCode .skip compareIp a2⟩
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      3 before (getTokenLoopSkip before) world world [] :=
    .cpu active s0 f0 (.cpu lookActive s1 f1 (.cpu compareActive s2 f2 (.zero _ _)))
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      3 before (getTokenLoopSkip before) world world [] :=
    .cpu (by rw [entry]; decide) s0 f0
      (.cpu (by rw [lookIp]; decide) s1 f1
        (.cpu (by rw [compareIp]; decide) s2 f2 (.zero _ _)))
  have full := get_token_loop_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,parentPrefix,scannerPrefix,full.2.2.1,full.2.2.2.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentDispatchDraft.admitted_token_parent_dispatch_three
namespace SectorLisp.X86.FirmwareAdmittedTokenParentPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTokenCpuObservedDraft FirmwareAdmittedTokenParentDispatchDraft

/- SOURCE_ONLY / UNCOMPILED. Four/six native CPU heads consume the actual
original natural-parent trace. Each guard is derived from the original saved
SP and actual SP-readonly site post. Both parent and IP118 prefixes survive. -/
theorem admitted_token_parent_prefix_four_six_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {count : Nat} {original before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary remaining, count=tokenLoopPrefixCount (readByteReg before .dl)+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (tokenLoopPrefixState auxiliary before) out world after events ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (tokenLoopPrefixCount (readByteReg before .dl)) before
        (tokenLoopPrefixState auxiliary before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (tokenLoopPrefixCount (readByteReg before .dl)) before
        (tokenLoopPrefixState auxiliary before) world world [] ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish ∧
      (∀ point, TokenLowerProtected before point →
        (tokenLoopPrefixState auxiliary before).memory point=before.memory point) ∧
      Compatible (tokenLoopPrefixState auxiliary before) world := by
  obtain ⟨middleCount,countEqual,tail,parentFront,scannerFront,middleCode,frame,middleCompatible⟩ :=
    admitted_token_parent_dispatch_three transport ready entry stack initial run
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := ready.upper
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have middleSp : (getTokenLoopSkip before).regs .sp=before.regs .sp :=
    frame.registers .sp (by decide)
  have middleActive : ¬(original.regs .sp).toNat<((getTokenLoopSkip before).regs .sp).toNat := by
    rw [middleSp]
    exact active
  have represented := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
  by_cases space : (readByteReg before .dl).toNat≤32
  · have middleIp : (getTokenLoopSkip before).ip=96 := by
      simpa only [if_pos space] using frame.entry
    obtain ⟨auxiliary,remaining,zeroEqual,zeroFrame,remainingTail,remainingCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport middleCode .zero middleIp
        middleActive middleCompatible tail
    simp only [getTokenSiteLength] at zeroFrame remainingTail remainingCompatible
    change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
      (getTokenLoopKeyboard auxiliary before) out world after events at remainingTail
    change Compatible (getTokenLoopKeyboard auxiliary before) world at remainingCompatible
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,?_,?_,full.2.2.1,full.2.2.2,?_,?_⟩
    · simp only [tokenLoopPrefixCount,if_pos space]
      omega
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingTail
    · have step : RuntimeCore.Step (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) :=
        ⟨auxiliary,get_token_site_step middleCode .zero middleIp auxiliary⟩
      have one : AdmittedBiosPrefix Protected
          (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
          1 (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) world world [] :=
        .cpu middleActive step zeroFrame (.zero _ _)
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_pos space,List.nil_append] using
        parentFront.append_prefix one
    · have step : RuntimeCore.Step (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) :=
        ⟨auxiliary,get_token_site_step middleCode .zero middleIp auxiliary⟩
      have one : AdmittedBiosPrefix Protected (fun current => current.ip=118)
          1 (getTokenLoopSkip before) (getTokenLoopKeyboard auxiliary before) world world [] :=
        .cpu (by rw [middleIp]; decide) step zeroFrame (.zero _ _)
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_pos space,List.nil_append] using
        scannerFront.append_prefix one
    · intro point protection
      exact get_token_loop_lower_frame ready entry auxiliary world protection
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingCompatible
  · have middleIp : (getTokenLoopSkip before).ip=94 := by
      simpa only [if_neg space] using frame.entry
    have middleCs : (getTokenLoopSkip before).segments .cs=0x7c0 :=
      (congrFun frame.segments .cs).trans ready.cs
    have middleEs : (getTokenLoopSkip before).segments .es=0x7c0 :=
      (congrFun frame.segments .es).trans ready.es
    have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      exact ready.heapSeparate
    have store := get_token_store_execution middleCode middleIp (frame.direction.trans ready.forward) world
    have storePost := store.2.2.1
    have storeCode := get_token_store_code middleCode middleCs middleEs (by omega)
    obtain ⟨storeAux,storeCount,storeEqual,storeFrame,storeTail,storeCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport middleCode .store middleIp
        middleActive middleCompatible tail
    have storeFixed : RuntimeCore.execute storeAux (getTokenSiteInstruction .store) 1 (getTokenLoopSkip before)=
        getTokenStore (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at storeFrame storeTail storeCompatible
    rw [storeFixed] at storeFrame storeTail storeCompatible
    have storeSp : (getTokenStore (getTokenLoopSkip before)).regs .sp=(getTokenLoopSkip before).regs .sp :=
      storePost.registers .sp (by decide)
    have storeActive : ¬(original.regs .sp).toNat<((getTokenStore (getTokenLoopSkip before)).regs .sp).toNat := by
      rw [storeSp]
      exact middleActive
    obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeFrame,exchangeTail,exchangeCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport storeCode .exchange storePost.entry
        storeActive storeCompatible storeTail
    have exchangeFixed : RuntimeCore.execute exchangeAux (getTokenSiteInstruction .exchange) 1
        (getTokenStore (getTokenLoopSkip before))=getTokenExchange (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at exchangeFrame exchangeTail exchangeCompatible
    rw [exchangeFixed] at exchangeFrame exchangeTail exchangeCompatible
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    have exchangeSp : (getTokenExchange (getTokenLoopSkip before)).regs .sp=
        (getTokenStore (getTokenLoopSkip before)).regs .sp := rfl
    have exchangeActive : ¬(original.regs .sp).toNat<((getTokenExchange (getTokenLoopSkip before)).regs .sp).toNat := by
      rw [exchangeSp]
      exact storeActive
    obtain ⟨auxiliary,remaining,zeroEqual,zeroFrame,remainingTail,remainingCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport exchangeCode .zero exchangeIp
        exchangeActive exchangeCompatible exchangeTail
    simp only [getTokenSiteLength] at zeroFrame remainingTail remainingCompatible
    change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
      (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) out world after events at remainingTail
    change Compatible (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world at remainingCompatible
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,?_,?_,full.2.2.1,full.2.2.2,?_,?_⟩
    · simp only [tokenLoopPrefixCount,if_neg space]
      omega
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingTail
    · have s0 : RuntimeCore.Step (getTokenLoopSkip before) (getTokenStore (getTokenLoopSkip before)) :=
        ⟨storeAux,get_token_site_step middleCode .store middleIp storeAux⟩
      have s1 : RuntimeCore.Step (getTokenStore (getTokenLoopSkip before)) (getTokenExchange (getTokenLoopSkip before)) :=
        ⟨exchangeAux,get_token_site_step storeCode .exchange storePost.entry exchangeAux⟩
      have s2 : RuntimeCore.Step (getTokenExchange (getTokenLoopSkip before))
          (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) :=
        ⟨auxiliary,get_token_site_step exchangeCode .zero exchangeIp auxiliary⟩
      have three : AdmittedBiosPrefix Protected
          (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
          3 (getTokenLoopSkip before) (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world world [] :=
        .cpu middleActive s0 storeFrame
          (.cpu storeActive s1 exchangeFrame (.cpu exchangeActive s2 zeroFrame (.zero _ _)))
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_neg space,List.nil_append] using
        parentFront.append_prefix three
    · have s0 : RuntimeCore.Step (getTokenLoopSkip before) (getTokenStore (getTokenLoopSkip before)) :=
        ⟨storeAux,get_token_site_step middleCode .store middleIp storeAux⟩
      have s1 : RuntimeCore.Step (getTokenStore (getTokenLoopSkip before)) (getTokenExchange (getTokenLoopSkip before)) :=
        ⟨exchangeAux,get_token_site_step storeCode .exchange storePost.entry exchangeAux⟩
      have s2 : RuntimeCore.Step (getTokenExchange (getTokenLoopSkip before))
          (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) :=
        ⟨auxiliary,get_token_site_step exchangeCode .zero exchangeIp auxiliary⟩
      have three : AdmittedBiosPrefix Protected (fun current => current.ip=118)
          3 (getTokenLoopSkip before) (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world world [] :=
        .cpu (by rw [middleIp]; decide) s0 storeFrame
          (.cpu (by rw [storePost.entry]; decide) s1 exchangeFrame
            (.cpu (by rw [exchangeIp]; decide) s2 zeroFrame (.zero _ _)))
      simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_neg space,List.nil_append] using
        scannerFront.append_prefix three
    · intro point protection
      exact get_token_loop_lower_frame ready entry auxiliary world protection
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingCompatible

end SectorLisp.X86.FirmwareAdmittedTokenParentPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentPrefixDraft.admitted_token_parent_prefix_four_six_suffix
