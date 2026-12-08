import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.BiosExecutionUntilInversion
import SectorLisp.X86.GetObjectCallerCut
import SectorLisp.X86.GetObjectCallerDepth
import SectorLisp.X86.GetObjectCallerDispatch
import SectorLisp.X86.GetObjectCallerPrelude
import SectorLisp.X86.GetObjectCallerScan
import SectorLisp.X86.GetObjectCallerTokenReturn
import SectorLisp.X86.GetObjectDispatch
import SectorLisp.X86.GetObjectTokenBackward
import SectorLisp.X86.GetObjectTokenDispatchBridge
import SectorLisp.X86.GetObjectTokenEntryResources
import SectorLisp.X86.GetTokenCallerDecision
import SectorLisp.X86.GetTokenCallerDispatch
import SectorLisp.X86.GetTokenCallerEcho
import SectorLisp.X86.GetTokenCallerEchoCr
import SectorLisp.X86.GetTokenCallerEchoPrelude
import SectorLisp.X86.GetTokenCallerEchoSingle
import SectorLisp.X86.GetTokenCallerIteration
import SectorLisp.X86.GetTokenCallerKeyboard
import SectorLisp.X86.GetTokenCallerKeyboardDecision
import SectorLisp.X86.GetTokenCallerKeyboardEcho
import SectorLisp.X86.GetTokenCallerPrefix
import SectorLisp.X86.GetTokenCallerReturn
import SectorLisp.X86.GetTokenCallerScan
import SectorLisp.X86.GetTokenDecision
import SectorLisp.X86.GetTokenEchoCr
import SectorLisp.X86.GetTokenEchoFrames
import SectorLisp.X86.GetTokenEchoSingle
import SectorLisp.X86.GetTokenEchoWitness
import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenIterationInversion
import SectorLisp.X86.GetTokenKeyboardDecision
import SectorLisp.X86.GetTokenKeyboardEcho
import SectorLisp.X86.GetTokenKeyboardRepresentation
import SectorLisp.X86.GetTokenLoopDispatch
import SectorLisp.X86.GetTokenLoopResources
import SectorLisp.X86.GetTokenProcedureScanBackward
import SectorLisp.X86.GetTokenScanBackward
import SectorLisp.X86.GetTokenSites
import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.PutCharBiosFrames
import SectorLisp.X86.PutCharCallerCr
import SectorLisp.X86.PutCharCallerCrPrefix
import SectorLisp.X86.PutCharCallerEntry
import SectorLisp.X86.PutCharCallerTail
import SectorLisp.X86.PutCharCr
import SectorLisp.X86.PutCharCrPrefix
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharReturn
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.PutCharUntilHeads
import SectorLisp.X86.PutLf
import SectorLisp.X86.ReaderCallerBoundary
import SectorLisp.X86.ReaderCallerReturnBoundary
import SectorLisp.X86.TokenDecisionCallerStage
import SectorLisp.X86.TokenDecisionStages
import SectorLisp.X86.TokenScanFirmware

import SectorLisp.X86.ReaderListObservedGoal
import SectorLisp.X86.RuntimeReadFirstReturnRefinement
import SectorLisp.X86.GetObjectReaderWholePrefix
import SectorLisp.X86.GetObjectListWholeEntry
import SectorLisp.X86.GetObjectReaderPrefixReturn

namespace SectorLisp.X86
open AssemblyConcrete
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual decoded marker guards, derived from non-wrapping SP resources. -/
theorem reader_boundary_marker_active {halt : State → Prop} {original st : State}
    {depth : Nat} {offset : Word}
    (boundary : ReaderCallerBoundary original halt) (covered : depth≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) :
    ¬(st.ip=118 ∨ halt st) := by
  intro hit
  rcases hit with ip | stopped
  · exact apart (entry.symm.trans ip)
  · exact reader_caller_boundary_saved_active boundary covered stack stopped

theorem reader_boundary_marker_count {halt : State → Prop} {original st out : State}
    {depth count : Nat} {offset : Word} {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt) (covered : depth≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil (fun state => state.ip=118 ∨ halt state) count st out world after events) : count≠0 :=
  reader_boundary_until_nonempty (reader_boundary_marker_active boundary covered entry apart bounded stack) run

theorem reader_boundary_depth_active {halt : State → Prop} {original st : State} {depth : Nat}
    (boundary : ReaderCallerBoundary original halt) (covered : depth≤(original.regs .sp).toNat)
    (bounded : depth<65534) (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) : ¬halt st :=
  reader_caller_boundary_saved_active boundary covered stack
-- Actual generic-boundary layer: GetTokenCallerDispatch


private theorem strict_gettokencallerdispatch_marker_active {halt : State → Prop} {original st : State} {offset : Word}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2) :
    ¬(fun state => state.ip=118 ∨ halt state) st := by
  intro hit
  rcases hit with ip | caller
  · exact apart (entry.symm.trans ip)
  · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) stack caller

private theorem strict_gettokencallerdispatch_marker_count {halt : State → Prop} {original st out : State} {offset : Word} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact strict_gettokencallerdispatch_marker_active boundary (by omega) entry apart stack stopped

/-- The actual88/90/92 CPU dispatch must execute before either118 or the
original READ caller can halt. Actual SPorig−2 and each decoded IP establish
nonemptiness locally; a successful scanner endpoint is never assumed.
The same remaining trace and read-only status/register frame are retained. -/
theorem get_token_boundary_until_dispatch {halt : State → Prop} {original before out : State} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded before) (entry : before.ip=88)
    (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 3 before (getTokenLoopSkip before) world world [] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (getTokenLoopSkip before) out world after events ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧ GetTokenLoopDispatchPost before (getTokenLoopSkip before) := by
  have lookIp : (getTokenLoopLook before).ip=90 := by change before.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by change (getTokenLoopLook before).ip+2=92; rw [lookIp]; rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  have lookStack : (getTokenLoopLook before).regs .sp=original.regs .sp-2 := stack
  have compareStack : (getTokenLoopSpace before).regs .sp=original.regs .sp-2 := stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := get_token_until_cpu_head code .look entry
    (strict_gettokencallerdispatch_marker_count boundary (by omega) entry (by decide) stack run) run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .look) 2 before=getTokenLoopLook before := rfl
  simp only [getTokenSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,secondCount,secondEqual,secondTail⟩ := get_token_until_cpu_head lookCode .space lookIp
    (strict_gettokencallerdispatch_marker_count boundary (by omega) lookIp (by decide) lookStack firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .space) 2 (getTokenLoopLook before)=getTokenLoopSpace before := rfl
  simp only [getTokenSiteLength] at secondTail
  rw [secondFixed] at secondTail
  obtain ⟨thirdAux,remaining,thirdEqual,tail⟩ := get_token_until_cpu_head compareCode .skip compareIp
    (strict_gettokencallerdispatch_marker_count boundary (by omega) compareIp (by decide) compareStack secondTail) secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .skip) 2 (getTokenLoopSpace before)=getTokenLoopSkip before := rfl
  simp only [getTokenSiteLength] at tail
  rw [thirdFixed] at tail
  have dispatch := get_token_loop_dispatch_execution code entry world
  have firstStep : RuntimeCore.Step before (getTokenLoopLook before) :=
    ⟨false,get_token_site_step code .look entry false⟩
  have secondStep : RuntimeCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    ⟨false,get_token_site_step lookCode .space lookIp false⟩
  have thirdStep : RuntimeCore.Step (getTokenLoopSpace before) (getTokenLoopSkip before) :=
    ⟨false,get_token_site_step compareCode .skip compareIp false⟩
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 3 before
      (getTokenLoopSkip before) world world [] :=
    .cpu (strict_gettokencallerdispatch_marker_active boundary (by omega) entry (by decide) stack) firstStep
      (.cpu (strict_gettokencallerdispatch_marker_active boundary (by omega) lookIp (by decide) lookStack) secondStep
        (.cpu (strict_gettokencallerdispatch_marker_active boundary (by omega) compareIp (by decide) compareStack) thirdStep (.zero _ _)))
  exact ⟨remaining,by omega,prefixRun,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩


-- Actual generic-boundary layer: GetTokenCallerPrefix


private theorem strict_gettokencallerprefix_prefix_marker_active {halt : State → Prop} {original st : State} {offset : Word}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2) :
    ¬(fun state => state.ip=118 ∨ halt state) st := by
  intro hit
  rcases hit with ip | caller
  · exact apart (entry.symm.trans ip)
  · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) stack caller

private theorem strict_gettokencallerprefix_prefix_marker_count {halt : State → Prop} {original st out : State} {offset : Word} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact strict_gettokencallerprefix_prefix_marker_active boundary (by omega) entry apart stack stopped

/-- Actual88→98 append/no-append extraction before a READ caller return.
Local decoded IPs and SPorig−2 replace the successful endpoint118 premise.
The real XOR auxiliary choice comes from this same trace, whose remaining
CPU/BIOS tail is preserved with the full heap/token/table/caller prefix post. -/
theorem get_token_boundary_until_prefix {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {original before out : State}
    {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=tokenLoopPrefixCount (readByteReg before .dl)+remaining ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (tokenLoopPrefixState auxiliary before) out world after events ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish := by
  obtain ⟨middleCount,countEqual,dispatchPrefix,tail,middleCode,frame⟩ := get_token_boundary_until_dispatch boundary (by omega) ready.code entry stack run
  have middleStack : (getTokenLoopSkip before).regs .sp=original.regs .sp-2 :=
    (frame.registers .sp (by decide)).trans stack
  have represented := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
  by_cases space : (readByteReg before .dl).toNat≤32
  · have middleIp : (getTokenLoopSkip before).ip=96 := by simpa only [if_pos space] using frame.entry
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head middleCode .zero middleIp
      (strict_gettokencallerprefix_prefix_marker_count boundary (by omega) middleIp (by decide) middleStack tail) tail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (getTokenLoopKeyboard auxiliary before) out world after events at remainingTail
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2⟩
    · simp only [tokenLoopPrefixCount,if_pos space]
      omega
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingTail
  · have middleIp : (getTokenLoopSkip before).ip=94 := by simpa only [if_neg space] using frame.entry
    have middleCs : (getTokenLoopSkip before).segments .cs=0x7c0 := (congrFun frame.segments .cs).trans ready.cs
    have middleEs : (getTokenLoopSkip before).segments .es=0x7c0 := (congrFun frame.segments .es).trans ready.es
    have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      exact ready.heapSeparate
    have store := get_token_store_execution middleCode middleIp (frame.direction.trans ready.forward) world
    have storePost := store.2.2.1
    have storeStack : (getTokenStore (getTokenLoopSkip before)).regs .sp=original.regs .sp-2 :=
      (storePost.registers .sp (by decide)).trans middleStack
    have storeCode := get_token_store_code middleCode middleCs middleEs (by omega)
    obtain ⟨storeAux,storeCount,storeEqual,storeTail⟩ := get_token_until_cpu_head middleCode .store middleIp
      (strict_gettokencallerprefix_prefix_marker_count boundary (by omega) middleIp (by decide) middleStack tail) tail
    have storeFixed : RuntimeCore.execute storeAux (getTokenSiteInstruction .store) 1 (getTokenLoopSkip before)=
        getTokenStore (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at storeTail
    rw [storeFixed] at storeTail
    obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := get_token_until_cpu_head storeCode .exchange storePost.entry
      (strict_gettokencallerprefix_prefix_marker_count boundary (by omega) storePost.entry (by decide) storeStack storeTail) storeTail
    have exchangeFixed : RuntimeCore.execute exchangeAux (getTokenSiteInstruction .exchange) 1 (getTokenStore (getTokenLoopSkip before))=
        getTokenExchange (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at exchangeTail
    rw [exchangeFixed] at exchangeTail
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    have exchangeStack : (getTokenExchange (getTokenLoopSkip before)).regs .sp=original.regs .sp-2 := storeStack
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head exchangeCode .zero exchangeIp
      (strict_gettokencallerprefix_prefix_marker_count boundary (by omega) exchangeIp (by decide) exchangeStack exchangeTail) exchangeTail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) out world after events at remainingTail
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2⟩
    · simp only [tokenLoopPrefixCount,if_neg space]
      omega
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingTail


-- Actual generic-boundary layer: GetTokenCallerKeyboard


/-- Actual keyboard-return resources before echo. The real key/queue and
BIOS frame are retained alongside complete Lisp/token/table/code resources.
This contract is derived from the actual finite firmware witness. -/
structure GetTokenBoundaryKeyboardPost (halt : State → Prop) (semantic : AssemblyLisp.EvalState)
    (original before out : State) (key : BiosKey) (world after : BiosWorld)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  keyboard : GetTokenKeyboardPost before out key world after
  representation : EvalMemoryRep semantic out
  «prefix» : TokenPrefixRep out scratch token
  symbols : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  stack : out.regs .sp=original.regs .sp-2
  active : ¬(fun state => state.ip=118 ∨ halt state) out

/-- Invert the real INT98 in an arbitrary first118-or-caller trace. Its
actual firmware path supplies finite termination; the independent keyboard
ABI is applied to that same path. SPorig−2 and IP98 derive nonemptiness
without any successful scanner endpoint. The actual returned100 frame
retains the original caller depth and SAME remaining BIOS/CPU tail. -/
theorem get_token_boundary_until_keyboard {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {original before out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (stack : before.regs .sp=original.regs .sp-2)
    (assumption : KeyboardFirmwareAssumption before world)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+remaining ∧ events=.keyboard keyboard.key::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (keyboard.firmwareCount+2)
        before (iretData keyboard.exited) world keyboard.after [.keyboard keyboard.key] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining
        (iretData keyboard.exited) out keyboard.after after tailEvents ∧
      GetTokenBoundaryKeyboardPost halt semantic original before (iretData keyboard.exited)
        keyboard.key world keyboard.after scratch token records finish := by
  have active : ¬(fun state => state.ip=118 ∨ halt state) before := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (98 : Word)≠118) (entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) stack caller
  have nonempty : count≠0 := by
    intro zero
    subst count
    have stopped := bios_until_stopped run
    have steps := bios_until_steps run
    cases steps
    exact active stopped
  obtain ⟨keyboard,remaining,tailEvents,cost,eventOrder,tail⟩ :=
    get_token_until_keyboard_witness code entry nonempty assumption run
  have layout : InterruptLayout before := ⟨ss,by omega,upper⟩
  have actual := keyboard_firmware_witness_execution keyboard layout code entry
  have post := actual.2.2
  have represented := get_token_keyboard_eval_memory rep layout post
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keptPrefix := get_token_keyboard_prefix prefixRep layout post rep.heap.ds high
  have symbols := get_token_keyboard_symbol_scan scanRep layout post rep.heap.ds (by omega)
  have loaded := get_token_keyboard_code layout post code cs
  have afterStack : (iretData keyboard.exited).regs .sp=original.regs .sp-2 := post.stack.trans stack
  have afterActive : ¬(fun state => state.ip=118 ∨ halt state) (iretData keyboard.exited) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (100 : Word)≠118) (post.entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) afterStack caller
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have call : BiosMachineCall (keyboard.firmwareCount+2) before (iretData keyboard.exited)
      world keyboard.after (.keyboard keyboard.key) :=
    .run decoded keyboard.valid keyboard.firmware keyboard.returned keyboard.service rfl
  exact ⟨keyboard,remaining,tailEvents,cost,eventOrder,bios_prefix_service_one active call,tail,
    ⟨post,represented,keptPrefix,symbols,loaded,afterStack,afterActive⟩⟩


-- Actual generic-boundary layer: GetTokenCallerEchoPrelude


/-- Actual100 MOVBPAX/CALL102 extraction before118 or caller return.
The same trace supplies the called state149 and tail; actual internal SP
proves both steps must occur without assuming the scanner endpoint.
The cache update, full heap/atomic/token/table and return105 are derived. -/
theorem get_token_boundary_until_echo_prelude {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {original st out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (getTokenEchoCall st) world world [] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (getTokenEchoCall st) out world after events ∧
      EvalMemoryRep (getTokenEchoState semantic st) (getTokenEchoCall st) ∧
      TokenPrefixRep (getTokenEchoCall st) scratch token ∧ SymbolScanRep (getTokenEchoCall st) 0 records finish ∧
      RuntimeCodeLoaded (getTokenEchoCall st) ∧ (getTokenEchoCall st).ip=149 ∧
      (getTokenEchoCall st).regs .sp=original.regs .sp-4 ∧
      loadWord (getTokenEchoCall st) .ss ((getTokenEchoCall st).regs .sp)=105 := by
  have cacheCode : RuntimeCodeLoaded (getTokenCache st) := code
  have cacheIp : (getTokenCache st).ip=102 := by change st.ip+2=102; rw [entry]; rfl
  have cacheStack : (getTokenCache st).regs .sp=original.regs .sp-2 := stack
  obtain ⟨cacheAux,cacheCount,cacheEqual,cacheTail⟩ := get_token_until_cpu_head code .cache entry
    (reader_boundary_marker_count (depth := 2) boundary (by omega) entry (by decide) (by decide) stack run) run
  have cacheFixed : RuntimeCore.execute cacheAux (getTokenSiteInstruction .cache) 2 st=getTokenCache st := rfl
  simp only [getTokenSiteLength] at cacheTail
  rw [cacheFixed] at cacheTail
  obtain ⟨callAux,remaining,callEqual,tail⟩ := get_token_until_cpu_head cacheCode .echo cacheIp
    (reader_boundary_marker_count (depth := 2) boundary (by omega) cacheIp (by decide) (by decide) cacheStack cacheTail) cacheTail
  have callFixed : RuntimeCore.execute callAux (getTokenSiteInstruction .echo) 3 (getTokenCache st)=getTokenEchoCall st := rfl
  simp only [getTokenSiteLength] at tail
  rw [callFixed] at tail
  have entered := get_token_echo_prelude_execution rep.heap code entry cs ss (by omega) upper world
  have represented := get_token_echo_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keptPrefix := get_token_echo_prefix prefixRep entry rep.heap.ds ss (by omega) upper high
  have symbols := get_token_echo_symbol_scan scanRep entry rep.heap.ds ss (by omega) upper (by omega)
  have echoStack : (getTokenEchoCall st).regs .sp=original.regs .sp-4 := by
    rw [(get_token_echo_registers st).1,stack]
    change original.regs .sp-BitVec.ofNat 16 2-BitVec.ofNat 16 2=original.regs .sp-BitVec.ofNat 16 4
    apply BitVec.eq_of_toNat_eq
    have bound := (original.regs .sp).isLt
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have cacheStep : RuntimeCore.Step st (getTokenCache st) := ⟨false,get_token_site_step code .cache entry false⟩
  have callStep : RuntimeCore.Step (getTokenCache st) (getTokenEchoCall st) :=
    ⟨false,get_token_site_step cacheCode .echo cacheIp false⟩
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (getTokenEchoCall st) world world [] :=
    .cpu (reader_boundary_marker_active (depth := 2) boundary (by omega) entry (by decide) (by decide) stack) cacheStep
      (.cpu (reader_boundary_marker_active (depth := 2) boundary (by omega) cacheIp (by decide) (by decide) cacheStack) callStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,represented,keptPrefix,symbols,entered.2.2.2.1,
    entered.2.2.2.2.1,echoStack,get_token_echo_return_word entry⟩


-- Actual generic-boundary layer: PutCharCallerEntry


/-- Invert actual MOVAH149 and INT151/firmware/IRET before a READ caller
return. The current internal SP depth and decoded IP establish nonemptiness,
without any successful scanner endpoint. The SAME real firmware supplies
its request/count/world/events and returned153 frame, code and guarded prefix.
The independent video ABI is applied only to that extracted actual body. -/
theorem put_char_boundary_until_entry_witness {halt : State → Prop} {original before out : State} {depth count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (bounded : depth<65534) (stack : before.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState before) world)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness (putCharRequestState before) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=1+(witness.firmwareCount+2+remaining) ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (1+(witness.firmwareCount+2))
        before (iretData witness.exited) world witness.after [.teletype witness.request] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining
        (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost (putCharRequestState before) (iretData witness.exited) witness.request world witness.after ∧
      RuntimeCodeLoaded (iretData witness.exited) ∧
      (iretData witness.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth ∧
      ¬(fun state => state.ip=118 ∨ halt state) (iretData witness.exited) := by
  obtain ⟨auxiliary,requestCount,requestEqual,requestTail⟩ := put_char_until_cpu_head code .request entry
    (reader_boundary_marker_count boundary (by omega) entry (by decide) bounded stack run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .request) 2 before=putCharRequestState before := rfl
  simp only [putCharSiteLength] at requestTail
  rw [fixed] at requestTail
  have requestIp : (putCharRequestState before).ip=151 := by
    change before.ip+2=151
    rw [entry]
    rfl
  have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
  have requestFrame := put_char_request_frame before
  have segments : (putCharRequestState before).segments=before.segments := requestFrame.2.2.2.1
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun segments .ss).trans layout.ss,by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestStack : (putCharRequestState before).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := requestSp.trans stack
  obtain ⟨witness,remaining,tailEvents,countEqual,eventList,tail⟩ := put_char_until_teletype_witness requestCode requestIp
    (reader_boundary_marker_count boundary (by omega) requestIp (by decide) bounded requestStack requestTail) assumption requestTail
  have call := teletype_firmware_witness_execution witness requestLayout requestCode requestIp
  have post := call.2.2
  have returnedCode := put_char_bios_code requestLayout post requestCode ((congrFun segments .cs).trans cs)
  have afterStack : (iretData witness.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    post.stack.trans requestStack
  have afterActive := reader_boundary_marker_active boundary (by omega) post.entry (by decide) bounded afterStack
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨false,RuntimeCore.runtime_operand_site code .at149 entry false⟩
  have requestPrefix := bios_prefix_cpu_one (halt := fun state => state.ip=118 ∨ halt state) (reader_boundary_marker_active boundary (by omega) entry (by decide) bounded stack) firstStep world
  have decoded := ArchitectureCore.runtime_decode_window requestCode 151 2 requestIp (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  have actualCall : BiosMachineCall (witness.firmwareCount+2) (putCharRequestState before)
      (iretData witness.exited) world witness.after (.teletype witness.request) :=
    .run decoded witness.valid witness.firmware witness.returned witness.service rfl
  have servicePrefix := bios_prefix_service_one (halt := fun state : State => state.ip=118 ∨ halt state)
    (reader_boundary_marker_active boundary (by omega) requestIp (by decide) bounded requestStack) actualCall
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (1+(witness.firmwareCount+2))
      before (iretData witness.exited) world witness.after [.teletype witness.request] := by
    simpa only [List.nil_append] using bios_prefix_append requestPrefix servicePrefix
  exact ⟨witness,remaining,tailEvents,by omega,eventList,prefixRun,tail,post,returnedCode,afterStack,afterActive⟩


-- Actual generic-boundary layer: PutCharCallerTail


private theorem putcharcallertail_boundary_output_step {st : State} 
    (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st) := by
  refine ⟨auxiliary,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code site entry]

/-- Actual output CPU suffixes before a READ caller marker. Local internal
SP/IP guards replace all successful endpoint118 premises; XOR extracts its
actual permitted AF, while RET uses actual RAM and restores one save depth. -/
theorem put_char_boundary_until_dispatch {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (putCharDispatch st) world world [] ∧ BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharDispatch st) out world after events ∧
      RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) := by
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareStack : (putCharCompare st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := put_char_until_cpu_head code .compare entry
    (reader_boundary_marker_count boundary (by omega) entry (by decide) bounded stack run) run
  have firstFixed : RuntimeCore.execute firstAux (putCharSiteInstruction .compare) 2 st=putCharCompare st := rfl
  simp only [putCharSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ := put_char_until_cpu_head compareCode .branch compareIp
    (reader_boundary_marker_count boundary (by omega) compareIp (by decide) bounded compareStack firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (putCharSiteInstruction .branch) 2 (putCharCompare st)=putCharDispatch st := rfl
  simp only [putCharSiteLength] at tail
  rw [secondFixed] at tail
  have dispatch := put_char_dispatch_execution code entry world
  have firstStep : RuntimeCore.Step st (putCharCompare st) := putcharcallertail_boundary_output_step code .compare entry false
  have secondStep : RuntimeCore.Step (putCharCompare st) (putCharDispatch st) :=
    putcharcallertail_boundary_output_step compareCode .branch compareIp false
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (putCharDispatch st) world world [] :=
    .cpu (reader_boundary_marker_active boundary (by omega) entry (by decide) bounded stack) firstStep
      (.cpu (reader_boundary_marker_active boundary (by omega) compareIp (by decide) bounded compareStack) secondStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

/-- Extract the actual XOR AL,7 at147 and its permitted AF, keeping the first-stop
remaining run at149. CR-to-LF meaning is supplied by put_lf_character when
the actual preceding branch establishes AL13. -/
theorem put_char_boundary_until_lf {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=147) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=1+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 1 st (putLfState auxiliary st) world world [] ∧ BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putLfState auxiliary st) out world after events ∧
      (putLfState auxiliary st).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary st) := by
  obtain ⟨auxiliary,remaining,equal,tail⟩ := put_char_until_cpu_head code .lf entry
    (reader_boundary_marker_count boundary (by omega) entry (by decide) bounded stack run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .lf) 2 st=putLfState auxiliary st := rfl
  simp only [putCharSiteLength] at tail
  rw [fixed] at tail
  have lf := (put_lf_execution code entry world).1 auxiliary
  have firstStep : RuntimeCore.Step st (putLfState auxiliary st) := putcharcallertail_boundary_output_step code .lf entry auxiliary
  exact ⟨auxiliary,remaining,by omega,
    bios_prefix_cpu_one (reader_boundary_marker_active boundary (by omega) entry (by decide) bounded stack) firstStep world,
    tail,lf.2.2.1,lf.2.2.2⟩

/-- Invert the complete non-CR153→actual caller suffix. The first-stop trace
supplies CMP/JE/XCHG/RET; no desired caller IP or returned AX is an input.
The existing instruction proof attaches the real register/stack/RAM frame. -/
theorem put_char_boundary_until_return {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (saved : 2≤depth) (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ remaining : Nat, count=4+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 4 st (putCharReturn st) world world [] ∧ BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharReturn st) out world after events ∧
      RuntimeCodeLoaded (putCharReturn st) ∧ PutCharReturnPost st (putCharReturn st) ∧
      (putCharReturn st).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) ∧
      ¬halt (putCharReturn st) := by
  obtain ⟨dispatchCount,dispatchEqual,dispatchPrefix,dispatchTail,dispatchCode,frame⟩ :=
    put_char_boundary_until_dispatch boundary (by omega) code entry bounded stack run
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using frame.entry
  have dispatchStack : (putCharDispatch st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    (congrFun frame.registers .sp).trans stack
  obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := put_char_until_cpu_head dispatchCode .exchange exchangeIp
    (reader_boundary_marker_count boundary (by omega) exchangeIp (by decide) bounded dispatchStack dispatchTail) dispatchTail
  have exchangeFixed : RuntimeCore.execute exchangeAux (putCharSiteInstruction .exchange) 1 (putCharDispatch st)=putCharExchange st := rfl
  simp only [putCharSiteLength] at exchangeTail
  rw [exchangeFixed] at exchangeTail
  have returnedIp : (putCharExchange st).ip=158 := by change (putCharDispatch st).ip+1=158; rw [exchangeIp]; rfl
  have returnedCode : RuntimeCodeLoaded (putCharExchange st) := dispatchCode
  have exchangeStack : (putCharExchange st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := dispatchStack
  obtain ⟨returnAux,remaining,returnEqual,tail⟩ := put_char_until_cpu_head returnedCode .returned returnedIp
    (reader_boundary_marker_count boundary (by omega) returnedIp (by decide) bounded exchangeStack exchangeTail) exchangeTail
  have returnFixed : RuntimeCore.execute returnAux (putCharSiteInstruction .returned) 1 (putCharExchange st)=putCharReturn st := rfl
  simp only [putCharSiteLength] at tail
  rw [returnFixed] at tail
  have returned := put_char_return_execution code entry notCr world
  have post := returned.2.2.2.1
  have afterStack : (putCharReturn st).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) := by
    rw [post.stack,stack]
    change original.regs .sp-BitVec.ofNat 16 depth+BitVec.ofNat 16 2=original.regs .sp-BitVec.ofNat 16 (depth-2)
    apply BitVec.eq_of_toNat_eq
    have bound := (original.regs .sp).isLt
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have exchangeStep : RuntimeCore.Step (putCharDispatch st) (putCharExchange st) :=
    putcharcallertail_boundary_output_step dispatchCode .exchange exchangeIp false
  have returnStep : RuntimeCore.Step (putCharExchange st) (putCharReturn st) :=
    putcharcallertail_boundary_output_step returnedCode .returned returnedIp false
  have tailPrefix : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 (putCharDispatch st)
      (putCharReturn st) world world [] :=
    .cpu (reader_boundary_marker_active boundary (by omega) exchangeIp (by decide) bounded dispatchStack) exchangeStep
      (.cpu (reader_boundary_marker_active boundary (by omega) returnedIp (by decide) bounded exchangeStack) returnStep (.zero _ _))
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 4 st (putCharReturn st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append dispatchPrefix tailPrefix
  exact ⟨remaining,by omega,prefixRun,tail,returned.2.2.1,post,afterStack,
    reader_boundary_depth_active (depth := depth-2) boundary (by omega) (by omega) afterStack⟩


-- Actual generic-boundary layer: PutCharCallerCrPrefix


/-- Actual first CR service and CMP/JE/XOR back to LF149 before a READ
caller return. The same firmware and AF are extracted; local internal SP
and decoded IP guards replace the successful endpoint118 premise. -/
theorem put_char_boundary_until_cr_prefix {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+6+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (video.firmwareCount+6)
        st (putCharLfStart auxiliary video.exited) world video.after [.teletype video.request] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharLfStart auxiliary video.exited) out video.after after tailEvents ∧
      PutCharCrPrefixPost st (putCharLfStart auxiliary video.exited) video.request world video.after ∧
      (putCharLfStart auxiliary video.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := by
  obtain ⟨video,videoCount,videoEvents,videoEqual,eventList,videoPrefix,videoTail,videoPost,videoCode,videoStack,videoActive⟩ :=
    put_char_boundary_until_entry_witness (depth := depth) boundary (by omega) code entry layout cs bounded stack assumption run
  have afterCr : readByteReg (iretData video.exited) .al=BitVec.ofNat 8 13 :=
    (put_char_trace_character videoPost).trans cr
  obtain ⟨dispatchCount,dispatchEqual,dispatchPrefix,dispatchTail,dispatchCode,dispatchPost⟩ :=
    put_char_boundary_until_dispatch (depth := depth) boundary (by omega) videoCode videoPost.entry bounded videoStack videoTail
  have lfIp : (putCharDispatch (iretData video.exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatchPost.entry
  have dispatchStack : (putCharDispatch (iretData video.exited)).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    (congrFun dispatchPost.registers .sp).trans videoStack
  obtain ⟨auxiliary,remaining,lfEqual,lfPrefix,tail,lfEntry,lfCode⟩ :=
    put_char_boundary_until_lf (depth := depth) boundary (by omega) dispatchCode lfIp bounded dispatchStack dispatchTail
  change BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharLfStart auxiliary video.exited) out video.after after videoEvents at tail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_prefix_execution code entry cs requestLayout cr video.valid video.firmware video.returned video.service video.abi auxiliary
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (video.firmwareCount+6)
      st (putCharLfStart auxiliary video.exited) world video.after [.teletype video.request] := by
    simpa [putCharLfStart,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_nil] using
      bios_prefix_append videoPrefix (bios_prefix_append dispatchPrefix lfPrefix)
  exact ⟨video,auxiliary,remaining,videoEvents,by omega,eventList,prefixRun,tail,full.2.2,full.2.2.stack.trans stack⟩


-- Actual generic-boundary layer: PutCharCallerCr


/-- Complete actual CR/LF two-service return before a READ caller marker.
Both finite firmware bodies and the intervening XOR AF come from the SAME
trace, retaining events/world/guards and full actual RAM/CPU return frame.
No supplied endpoint118 or replacement echo execution is assumed. -/
theorem put_char_boundary_until_cr {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (bounded : depth<65534) (saved : 2≤depth)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (secondAssumption : ∀ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=first.firmwareCount+second.firmwareCount+13+remaining ∧
      events=.teletype first.request::.teletype second.request::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (first.firmwareCount+second.firmwareCount+13)
        st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharReturn (iretData second.exited)) out second.after after tailEvents ∧
      PutCharCrPost st (putCharReturn (iretData second.exited)) (putCharLfStart auxiliary first.exited)
        first.request second.request world second.after ∧
      (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) ∧
      ¬halt (putCharReturn (iretData second.exited)) := by
  obtain ⟨first,auxiliary,lfCount,lfEvents,firstEqual,firstEvents,firstPrefix,lfTail,lfPost,lfStack⟩ :=
    put_char_boundary_until_cr_prefix (depth := depth) boundary (by omega) code entry bounded stack layout cs cr firstAssumption run
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun lfPost.segments .ss).trans layout.ss,
      by rw [lfPost.stack]; exact layout.lower,by rw [lfPost.stack]; exact layout.upper⟩
  have lfCs := (congrFun lfPost.segments .cs).trans cs
  obtain ⟨second,secondCount,tailEvents,secondEqual,secondEvents,secondPrefix,secondTail,secondPost,secondCode,secondStack,secondActive⟩ :=
    put_char_boundary_until_entry_witness (depth := depth) boundary (by omega) lfPost.code lfPost.entry lfLayout lfCs bounded lfStack
      (secondAssumption first auxiliary) lfTail
  have echoedLf : readByteReg (iretData second.exited) .al=BitVec.ofNat 8 10 :=
    (put_char_trace_character secondPost).trans lfPost.character
  have notCr : readByteReg (iretData second.exited) .al≠BitVec.ofNat 8 13 := by rw [echoedLf]; decide
  obtain ⟨remaining,returnEqual,returnPrefix,tail,returnCode,returnPost,returnStack,returnActive⟩ :=
    put_char_boundary_until_return (depth := depth) boundary (by omega) secondCode secondPost.entry bounded secondStack saved notCr secondTail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_execution code entry cs requestLayout cr first.valid first.firmware first.returned first.service first.abi
    auxiliary second.valid second.firmware second.returned second.service second.abi
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (first.firmwareCount+second.firmwareCount+13)
      st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_nil] using
      bios_prefix_append firstPrefix (bios_prefix_append secondPrefix returnPrefix)
  refine ⟨first,auxiliary,second,remaining,tailEvents,by omega,?_,prefixRun,tail,full.2.2,returnStack,returnActive⟩
  rw [firstEvents,secondEvents]


-- Actual generic-boundary layer: GetTokenCallerEchoSingle


/-- Complete actual non-CR echo100→105 extraction before READ caller return.
The same firmware and CPU suffix derive the full cache/token/heap/table/caller
frame and guarded prefix; returned SPorig−2 excludes early READ return.
No successful endpoint118, echo witness or desired output state is assumed.
The CR path remains covered separately, rather than globally excluded. -/
theorem get_token_boundary_until_echo_single {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+9+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (video.firmwareCount+9)
        st (putCharReturn (iretData video.exited)) world video.after [.teletype video.request] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharReturn (iretData video.exited)) out video.after after tailEvents ∧
      GetTokenEchoSinglePost semantic st (putCharReturn (iretData video.exited)) scratch token records finish ∧
      (putCharReturn (iretData video.exited)).regs .sp=original.regs .sp-2 ∧
      ¬(fun state => state.ip=118 ∨ halt state) (putCharReturn (iretData video.exited)) := by
  obtain ⟨echoCount,echoEqual,echoPrefix,echoTail,echoRep,echoToken,echoSymbols,echoCode,echoIp,echoStack,echoWord⟩ :=
    get_token_boundary_until_echo_prelude boundary (by omega) rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate stack run
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  obtain ⟨video,videoCount,tailEvents,videoEqual,eventList,videoPrefix,videoTail,videoPost,videoCode,videoStack,videoActive⟩ :=
    put_char_boundary_until_entry_witness (depth := 4) boundary (by omega) echoCode echoIp layout echoCs (by decide) echoStack assumption echoTail
  have echoed : readByteReg (iretData video.exited) .al=readByteReg st .al := by
    rw [put_char_trace_character videoPost]
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
    rfl
  have videoNotCr : readByteReg (iretData video.exited) .al≠BitVec.ofNat 8 13 := by rw [echoed]; exact notCr
  obtain ⟨remaining,returnEqual,returnPrefix,tail,returnCode,returnPost,returnStack,returnActive⟩ :=
    put_char_boundary_until_return (depth := 4) boundary (by omega) videoCode videoPost.entry (by decide) videoStack (by decide) videoNotCr videoTail
  have full := get_token_echo_single_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate notCr
    video.valid video.firmware video.returned video.service video.abi
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (video.firmwareCount+9)
      st (putCharReturn (iretData video.exited)) world video.after [.teletype video.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      bios_prefix_append echoPrefix (bios_prefix_append videoPrefix returnPrefix)
  have afterStack : (putCharReturn (iretData video.exited)).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  have afterActive := reader_boundary_marker_active (depth := 2) boundary (by omega) full.2.2.entry (by decide) (by decide) afterStack
  exact ⟨video,remaining,tailEvents,by omega,eventList,prefixRun,tail,full.2.2,afterStack,afterActive⟩


-- Actual generic-boundary layer: GetTokenCallerEchoCr


/-- Full actual CR echo100→105 before READ caller return. The original two
finite video handlers and XOR AF yield CR/LF requests, complete Lisp heap,
cache/token/table/caller frames and a guarded prefix with SAME remaining
execution. Returned SPorig−2 and IP105 exclude early READ return; there is
no successful endpoint118 or supplied echo-state premise. -/
theorem get_token_boundary_until_echo_cr {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (secondAssumption : ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=first.firmwareCount+second.firmwareCount+15+remaining ∧
      events=.teletype first.request::.teletype second.request::tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (first.firmwareCount+second.firmwareCount+15)
        st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (putCharReturn (iretData second.exited)) out second.after after tailEvents ∧
      GetTokenEchoCrPost semantic st (putCharReturn (iretData second.exited)) scratch token records finish ∧
      (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-2 ∧
      ¬(fun state => state.ip=118 ∨ halt state) (putCharReturn (iretData second.exited)) := by
  obtain ⟨echoCount,echoEqual,echoPrefix,echoTail,echoRep,echoToken,echoSymbols,echoCode,echoIp,echoStack,echoWord⟩ :=
    get_token_boundary_until_echo_prelude boundary (by omega) rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate stack run
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  have echoCr : readByteReg (getTokenEchoCall st) .al=BitVec.ofNat 8 13 := by
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
    exact cr
  obtain ⟨first,auxiliary,second,remaining,tailEvents,crEqual,eventList,crPrefix,tail,crPost,crStack,crActive⟩ :=
    put_char_boundary_until_cr (depth := 4) boundary (by omega) echoCode echoIp (by decide) (by decide) echoStack
      layout echoCs echoCr firstAssumption secondAssumption echoTail
  have full := get_token_echo_cr_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate cr
    first.valid first.firmware first.returned first.service first.abi auxiliary
    second.valid second.firmware second.returned second.service second.abi
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (first.firmwareCount+second.firmwareCount+15)
      st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using bios_prefix_append echoPrefix crPrefix
  have afterStack : (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  have afterActive := reader_boundary_marker_active (depth := 2) boundary (by omega) full.2.2.entry (by decide) (by decide) afterStack
  exact ⟨first,auxiliary,second,remaining,tailEvents,by omega,eventList,prefixRun,tail,full.2.2,afterStack,afterActive⟩


-- Actual generic-boundary layer: GetTokenCallerEcho


/-- Unified actual single-or-CR echo inverse before a READ caller marker.
The source byte selects only the proof case; every firmware body, AF, count,
world and event comes from the original trace. Both paths yield the same
full represented echo contract and original caller depth at105, without an
endpoint118 premise or supplied successful echo witness. -/
theorem get_token_boundary_until_echo {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (secondAssumption : readByteReg st .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (witness : GetTokenEchoFirmwareWitness st world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.count+remaining ∧ events=witness.events++tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) witness.count st witness.out world witness.after witness.events ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining witness.out out witness.after after tailEvents ∧
      GetTokenEchoPost semantic st witness.out scratch token records finish ∧ witness.out.regs .sp=original.regs .sp-2 ∧
      ¬(fun state => state.ip=118 ∨ halt state) witness.out := by
  by_cases cr : readByteReg st .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,countEqual,eventEqual,prefixRun,tail,post,afterStack,afterActive⟩ :=
      get_token_boundary_until_echo_cr boundary (by omega) rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate cr
        firstAssumption (secondAssumption cr) run
    refine ⟨.cr cr first auxiliary second,remaining,tailEvents,countEqual,?_,prefixRun,tail,get_token_echo_cr_post cr post,afterStack,afterActive⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual
  · obtain ⟨video,remaining,tailEvents,countEqual,eventEqual,prefixRun,tail,post,afterStack,afterActive⟩ :=
      get_token_boundary_until_echo_single boundary (by omega) rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate cr
        firstAssumption run
    refine ⟨.single cr video,remaining,tailEvents,countEqual,?_,prefixRun,tail,get_token_echo_single_post cr post,afterStack,afterActive⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual


-- Actual generic-boundary layer: GetTokenCallerKeyboardEcho


/-- Actual keyboard98 plus single-or-CR echo before READ caller return.
The SAME original finite firmware witnesses derive processed key, normalized
DL, cache, queue and complete Lisp/token/table/caller frames at105. Exact
count/event partitions and the guarded prefix preserve the original tail.
Only initial resources and independent ABIs are assumed; no successful
endpoint118, supplied token result or replacement firmware run is used. -/
theorem get_token_boundary_until_keyboard_echo {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=98) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (keyboardAssumption : KeyboardFirmwareAssumption st world)
    (firstAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
    (secondAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      readByteReg (iretData keyboard.exited) .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
        (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness st world)
      (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+echo.count+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (keyboard.firmwareCount+2+echo.count)
        st echo.out world echo.after (.keyboard keyboard.key::echo.events) ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining echo.out out echo.after after tailEvents ∧
      GetTokenKeyboardEchoPost semantic st echo.out keyboard.key world echo.after scratch token records finish ∧
      echo.out.regs .sp=original.regs .sp-2 ∧ ¬(fun state => state.ip=118 ∨ halt state) echo.out := by
  obtain ⟨keyboard,echoCount,echoEvents,keyEqual,keyEvents,keyPrefixRun,keyTail,keyResources⟩ :=
    get_token_boundary_until_keyboard boundary (by omega) rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
      stack keyboardAssumption run
  have keyPost := keyResources.keyboard
  have keyRep := keyResources.representation
  have keyPrefix := keyResources.prefix
  have keyScan := keyResources.symbols
  have keyCode := keyResources.code
  obtain ⟨echo,remaining,tailEvents,echoEqual,eventEqual,echoPrefixRun,tail,echoPost,afterStack,afterActive⟩ :=
    get_token_boundary_until_echo boundary (by omega) keyRep keyPrefix keyScan high keyCode keyPost.entry keyResources.stack
      ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
      (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper)
      (by intro symbol car cdr defined; rw [keyPost.stack]; exact fields symbol car cdr defined)
      (by rw [keyPost.stack]; exact tableSeparate)
      (firstAssumption keyboard) (secondAssumption keyboard) keyTail
  have full := get_token_keyboard_echo_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (keyboard.firmwareCount+2+echo.count)
      st echo.out world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.cons_append,List.nil_append] using bios_prefix_append keyPrefixRun echoPrefixRun
  refine ⟨keyboard,echo,remaining,tailEvents,by omega,?_,prefixRun,tail,full.2.2,afterStack,afterActive⟩
  rw [keyEvents,eventEqual]
  simp only [List.cons_append]


-- Actual generic-boundary layer: TokenDecisionCallerStage


/-- Extract each real token CMP/jump pair before a READ caller marker.
The third CMP has three bytes but one CPU instruction. Local decoded IPs
and internal SP guards replace endpoint118, retaining the same actual tail,
guarded prefix and complete register/RAM/status branch frame. -/
theorem token_stage_boundary_until {halt : State → Prop} {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : depth≤(original.regs .sp).toNat)
    (stage : TokenDecisionStage) (code : RuntimeCodeLoaded st)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (tokenStageJump stage st) world world [] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (tokenStageJump stage st) out world after events ∧
      RuntimeCodeLoaded (tokenStageJump stage st) ∧ TokenDecisionStagePost stage st (tokenStageJump stage st) := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage st) := by
    cases stage <;> exact code
  have compareIp : (tokenStageCompare stage st).ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change st.ip+_= _ <;> rw [entry] <;> rfl
  have compareFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageCompareSite stage)) (getTokenSiteLength (tokenStageCompareSite stage)) st=
        tokenStageCompare stage st := by
    intro auxiliary
    cases stage <;> rfl
  have branchFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageBranchSite stage)) (getTokenSiteLength (tokenStageBranchSite stage))
        (tokenStageCompare stage st)=tokenStageJump stage st := by
    intro auxiliary
    cases stage <;> rfl
  have compareStack : (tokenStageCompare stage st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := by
    cases stage <;> exact stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ :=
    get_token_until_cpu_head code (tokenStageCompareSite stage) entry
      (reader_boundary_marker_count boundary (by omega) entry (by cases stage <;> decide) bounded stack run) run
  rw [compareFixed firstAux] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ :=
    get_token_until_cpu_head compareCode (tokenStageBranchSite stage) compareIp
      (reader_boundary_marker_count boundary (by omega) compareIp (by cases stage <;> decide) bounded compareStack firstTail) firstTail
  rw [branchFixed secondAux] at tail
  have full := token_stage_execution stage code entry world
  have firstStep : RuntimeCore.Step st (tokenStageCompare stage st) := by
    have primitive : RuntimeCore.Step st (RuntimeCore.execute false
        (getTokenSiteInstruction (tokenStageCompareSite stage)) (getTokenSiteLength (tokenStageCompareSite stage)) st) :=
      ⟨false,get_token_site_step code (tokenStageCompareSite stage) entry false⟩
    simpa only [compareFixed false] using primitive
  have secondStep : RuntimeCore.Step (tokenStageCompare stage st) (tokenStageJump stage st) := by
    have primitive : RuntimeCore.Step (tokenStageCompare stage st) (RuntimeCore.execute false
        (getTokenSiteInstruction (tokenStageBranchSite stage)) (getTokenSiteLength (tokenStageBranchSite stage))
        (tokenStageCompare stage st)) :=
      ⟨false,get_token_site_step compareCode (tokenStageBranchSite stage) compareIp false⟩
    simpa only [branchFixed false] using primitive
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 st (tokenStageJump stage st) world world [] :=
    .cpu (reader_boundary_marker_active boundary (by omega) entry (by cases stage <;> decide) bounded stack) firstStep
      (.cpu (reader_boundary_marker_active boundary (by omega) compareIp (by cases stage <;> decide) bounded compareStack) secondStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,full.2.2.1,full.2.2.2.1⟩


-- Actual generic-boundary layer: GetTokenCallerDecision


/-- All actual105 token decision branches before a READ caller marker.
Old AL/new DL determine the two/four/six CPU comparisons and88/118 target;
SP guards establish every consumed step without an endpoint118 assumption.
The complete read-only branch post and SAME remaining trace are outputs. -/
theorem get_token_boundary_until_decision {halt : State → Prop} {count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=105) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ remaining : Nat, count=tokenDecisionCount (readByteReg st .al)+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) (tokenDecisionCount (readByteReg st .al))
        st (tokenDecisionState st) world world [] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (tokenDecisionState st) out world after events ∧
      RuntimeCodeLoaded (tokenDecisionState st) ∧ TokenDecisionPost st (tokenDecisionState st) := by
  obtain ⟨oneCount,oneEqual,onePrefix,oneTail,oneCode,onePost⟩ :=
    token_stage_boundary_until (depth := 2) boundary (by omega) .space code entry (by decide) stack run
  have full := get_token_decision_execution code entry world
  by_cases space : (readByteReg st .al).toNat≤32
  · refine ⟨oneCount,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
    · simpa only [tokenDecisionCount,if_pos space] using oneEqual
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using onePrefix
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneTail
  · have oneIp : (tokenStageJump .space st).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    obtain ⟨twoCount,twoEqual,twoPrefix,twoTail,twoCode,twoPost⟩ :=
      token_stage_boundary_until (depth := 2) boundary (by omega) .paren oneCode oneIp (by decide)
        ((congrFun onePost.registers .sp).trans stack) oneTail
    have oneAl : readByteReg (tokenStageJump .space st) .al=readByteReg st .al := by
      unfold readByteReg
      rw [onePost.registers]
    by_cases paren : (readByteReg st .al).toNat≤41
    · refine ⟨twoCount,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_pos paren]
        omega
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne,List.nil_append]
          using bios_prefix_append onePrefix twoPrefix
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoTail
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space st)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      obtain ⟨remaining,threeEqual,threePrefix,tail,threeCode,threePost⟩ :=
        token_stage_boundary_until (depth := 2) boundary (by omega) .lookahead twoCode twoIp (by decide)
          ((congrFun twoPost.registers .sp).trans ((congrFun onePost.registers .sp).trans stack)) twoTail
      refine ⟨remaining,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_neg paren]
        omega
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append]
          using bios_prefix_append onePrefix (bios_prefix_append twoPrefix threePrefix)
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using tail


-- Actual generic-boundary layer: GetTokenCallerKeyboardDecision


/-- Actual keyboard/echo/decision98→88-or118 before READ caller return.
Original processed key and pending DL determine the normalized byte/cache,
comparison budget and target. The same CPU/firmware witnesses yield the full
Lisp/token/table/caller post, guarded prefix and SAME remaining trace.
Internal SP is preserved; no successful endpoint118 premise is used. -/
theorem get_token_boundary_until_keyboard_decision {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=98) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (keyboardAssumption : KeyboardFirmwareAssumption st world)
    (firstAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
    (secondAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      readByteReg (iretData keyboard.exited) .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
        (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count st out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness st world)
      (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl)+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state))
        (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl))
        st (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (tokenDecisionState echo.out) out echo.after after tailEvents ∧
      GetTokenKeyboardDecisionPost semantic st (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish ∧
      (tokenDecisionState echo.out).regs .sp=original.regs .sp-2 ∧
      ¬halt (tokenDecisionState echo.out) := by
  obtain ⟨keyboard,echo,decisionCount,tailEvents,echoEqual,eventEqual,echoPrefix,decisionTail,echoPost,echoStack,echoActive⟩ :=
    get_token_boundary_until_keyboard_echo boundary (by omega) rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate
      keyboardAssumption firstAssumption secondAssumption run
  obtain ⟨remaining,decisionEqual,decisionPrefix,tail,decisionCode,decisionPost⟩ :=
    get_token_boundary_until_decision boundary (by omega) echoPost.code echoPost.entry echoStack decisionTail
  have countSame : tokenDecisionCount (readByteReg echo.out .al)=tokenDecisionCount (readByteReg st .dl) :=
    congrArg tokenDecisionCount echoPost.oldCharacter
  have full := get_token_keyboard_decision_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  rw [countSame] at decisionEqual decisionPrefix
  have prefixRun : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state))
      (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl))
      st (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.append_nil] using bios_prefix_append echoPrefix decisionPrefix
  have afterStack : (tokenDecisionState echo.out).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  exact ⟨keyboard,echo,remaining,tailEvents,by omega,eventEqual,prefixRun,tail,full.2.2,afterStack,
    reader_boundary_depth_active (depth := 2) boundary (by omega) (by decide) afterStack⟩


-- Actual generic-boundary layer: GetTokenCallerIteration


/-- One full actual88 iteration before the first118-or-READ-caller marker.
The real XOR AF and keyboard/echo firmware are extracted from the SAME trace.
Initial resource/ABI conditions derive appended token, processed key/cache,
normalized DL,88/118 target and full caller/memory frames. SPorig−2 is an
output frame and prevents an early caller return; endpoint118 is not assumed. -/
theorem get_token_boundary_until_iteration {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {count : Nat} {original before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (assumption : TokenIterationFirmwareAssumption before world)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ (firmware : TokenIterationFirmware before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=tokenLoopPrefixCount (readByteReg before .dl)+
        (firmware.keyboard.firmwareCount+2+firmware.echo.count+tokenDecisionCount (readByteReg before .dl))+remaining ∧
      events=(.keyboard firmware.keyboard.key::firmware.echo.events)++tailEvents ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining (tokenDecisionState firmware.echo.out) out firmware.echo.after after tailEvents ∧
      GetTokenIterationPost semantic before (tokenDecisionState firmware.echo.out) firmware.keyboard.key
        world firmware.echo.after scratch token records finish ∧
      (tokenDecisionState firmware.echo.out).regs .sp=original.regs .sp-2 ∧
      ¬halt (tokenDecisionState firmware.echo.out) := by
  obtain ⟨auxiliary,keyCount,prefixEqual,keyTail,prefixCode,prefixPost⟩ := get_token_boundary_until_prefix boundary (by omega) ready entry stack run
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun prefixPost.segments .cs).trans ready.cs
  have middleSs := (congrFun prefixPost.segments .ss).trans ready.ss
  obtain ⟨keyboard,echo,remaining,tailEvents,keyEqual,eventEqual,keyPrefix,tail,keyPost,keyStack,keyActive⟩ :=
    get_token_boundary_until_keyboard_decision boundary (by omega) prefixPost.represented prefixPost.prefix prefixPost.symbols ready.scratchHigh
      prefixCode prefixPost.entry (middleSp.trans stack) middleCs middleSs
      (by rw [middleSp]; exact ready.lower) (by rw [middleSp]; exact ready.upper)
      (by intro symbol car cdr defined; rw [middleSp]; exact ready.atomicSeparate symbol car cdr defined)
      (by rw [middleSp]; exact ready.tableSeparate)
      (assumption.keyboard auxiliary) (assumption.echo auxiliary) (assumption.echoCr auxiliary) keyTail
  have countSame : tokenDecisionCount (readByteReg (tokenLoopPrefixState auxiliary before) .dl)=
      tokenDecisionCount (readByteReg before .dl) := congrArg tokenDecisionCount prefixPost.pending
  rw [countSame] at keyEqual
  have full := get_token_iteration_execution auxiliary keyboard echo ready.representation ready.prefix ready.symbols
    ready.scratchHigh ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward
    ready.cs ready.es ready.ss ready.lower ready.upper ready.atomicSeparate ready.tableSeparate
  exact ⟨⟨auxiliary,keyboard,echo⟩,remaining,tailEvents,by
    change count=tokenLoopPrefixCount (readByteReg before .dl)+(keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))+remaining
    omega,eventEqual,tail,full.2.2,keyStack,keyActive⟩


-- Actual generic-boundary layer: GetTokenCallerScan


/-- Any actual finite loop88 run ending at first118-or-READ-caller must
compute a scanner result and actually end at118. Induction consumes the real
processed-key queue; each full iteration retains SPorig−2. Thus early READ
return is excluded by proved CPU/firmware frames, not by an endpoint premise.
No finite firmware supply, selected token or recursive machine post is given. -/
theorem get_token_boundary_scan_backward {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {scratch finish count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {keys : List BiosKey} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ result, scanToken (readByteReg before .dl) token keys=some result ∧
      GetTokenScanPost semantic before out after scratch records finish result := by
  induction keys generalizing semantic before world token count out after events with
  | nil =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post,nextStack,nextActive⟩ :=
      get_token_boundary_until_iteration boundary (by omega) ready entry stack (assumptions.next supplyReady entry) run
    have queue := post.queue
    rw [input] at queue
    cases queue
  | cons key rest ih =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post,nextStack,nextActive⟩ :=
      get_token_boundary_until_iteration boundary (by omega) ready entry stack (assumptions.next supplyReady entry) run
    have heads : key::rest=firmware.keyboard.key::firmware.echo.after.keys := input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : firmware.keyboard.key=key := equal.1.symm
    have afterInput : firmware.echo.after.keys=rest := equal.2.symm
    rw [keySame] at post
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : (tokenDecisionState firmware.echo.out).ip=88 := post.entry.trans keepScanning
      obtain ⟨next,nextObserved,tailPost⟩ :=
        ih (semantic := keyboardEchoState semantic key) (before := tokenDecisionState firmware.echo.out)
          (world := firmware.echo.after) (token := appendTokenByte (readByteReg before .dl) token)
          nextReady afterInput nextEntry nextStack tail
      have tailObserved : scanToken (normalizeEchoByte key.ascii) (appendTokenByte (readByteReg before .dl) token) rest=some next := by
        rw [← post.newCharacter]
        exact nextObserved
      have observed : scanToken (readByteReg before .dl) token (key::rest)=some {next with consumed := next.consumed+1} := by
        rw [scan_token_more (readByteReg before .dl) token key rest keepScanning,tailObserved]
        rfl
      have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
          loadWord out .ss offset=loadWord before .ss offset := by
        intro offset above bound
        have middleAbove : ((tokenDecisionState firmware.echo.out).regs .sp).toNat≤offset.toNat := by
          rw [post.stack]
          exact above
        exact (tailPost.caller offset middleAbove bound).trans (post.caller offset above bound)
      have finalPost : GetTokenScanPost semantic before out after scratch records finish {next with consumed := next.consumed+1} :=
        ⟨tailPost.entry,tailPost.ready,tailPost.pending,tailPost.cache,tailPost.remaining,
          tailPost.stack.trans post.stack,tailPost.segments.trans post.segments,
          tailPost.direction.trans post.direction,tailPost.interrupt.trans post.interrupt,
          tailPost.trap.trans post.trap,caller,
          by intro reg notAx notDx notSp notBp notSi notDi;
             exact (tailPost.registers reg notAx notDx notSp notBp notSi notDi).trans
               (post.registers reg notAx notDx notSp notBp notSi notDi)⟩
      exact ⟨_,observed,finalPost⟩
    · have stopped : (tokenDecisionState firmware.echo.out).ip=118 := post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail (Or.inl stopped)
      cases sameOut
      cases sameAfter
      have finalReady : TokenLoopReady (keyboardEchoState semantic key) (tokenDecisionState firmware.echo.out)
          scratch (appendTokenByte (readByteReg before .dl) token) records finish firmware.echo.after.keys.length := by
        rw [afterInput]
        exact nextReady
      have finalPost : GetTokenScanPost semantic before (tokenDecisionState firmware.echo.out) firmware.echo.after scratch records finish
          ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,rest,1⟩ :=
        ⟨stopped,finalReady,post.newCharacter,post.cache,afterInput,
          post.stack,post.segments,post.direction,post.interrupt,post.trap,post.caller,post.registers⟩
      exact ⟨_,scan_token_stop _ _ _ _ keepScanning,finalPost⟩

/-- Retarget the SAME actual marker run to first118 after the proved loop
inversion has excluded early caller return. No new execution is chosen. -/
theorem get_token_boundary_scan_until {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {scratch finish count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {keys : List BiosKey} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ result : TokenScanResult, scanToken (readByteReg before .dl) token keys=some result ∧
      GetTokenScanPost semantic before out after scratch records finish result ∧
      BiosExecutionUntil (fun state => state.ip=118) count before out world after events ∧
      ¬halt out := by
  obtain ⟨result,observed,post⟩ := get_token_boundary_scan_backward boundary (by omega) assumptions ready input entry stack run
  have first118 := bios_until_retarget run (fun state hit => Or.inl hit) post.entry
  exact ⟨result,observed,post,first118,
    reader_boundary_depth_active (depth := 2) boundary (by omega) (by decide) (post.stack.trans stack)⟩


-- Actual generic-boundary layer: GetObjectCallerPrelude
/-- The real182 CALL and86 MOV cannot satisfy the READ caller-return
boundary. From initial Lisp/stack resources and ANY actual first118-or-caller
execution, extract both instructions, initialized empty-token loop resources
and the SAME tail at88. No endpoint118 assumption is used; the caller guard
is proved from actual SPorig−2 and the actual instruction IP. -/
theorem get_object_boundary_loop_entry {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {finish count : Nat}
    {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary before halt)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) count before out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 before
        (getTokenEnter (getObjectTokenCall before)) world world [] ∧
      BiosExecutionUntil ((fun state => state.ip=118 ∨ halt state)) remaining
        (getTokenEnter (getObjectTokenCall before)) out world after events ∧
      TokenLoopReady semantic (getTokenEnter (getObjectTokenCall before))
        (32768+4*semantic.data.next) [] records finish world.keys.length ∧
      (getTokenEnter (getObjectTokenCall before)).regs .sp=before.regs .sp-2 ∧
      ¬(fun state => state.ip=118 ∨ halt state) (getTokenEnter (getObjectTokenCall before)) := by
  have beforeActive : ¬(fun state => state.ip=118 ∨ halt state) before := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (182 : Word)≠118) (entry.symm.trans ip)
    · exact reader_caller_boundary_same_active boundary rfl caller
  obtain ⟨calledRemaining,callCost,callPrefix,callTail⟩ := get_object_caller_until_call code entry beforeActive run
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have calledStack : (getObjectTokenCall before).regs .sp=before.regs .sp-2 := (get_object_token_call_registers before).1
  have calledActive : ¬(fun state => state.ip=118 ∨ halt state) (getObjectTokenCall before) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (86 : Word)≠118) (prepared.entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) calledStack caller
  obtain ⟨remaining,enterCost,enterPrefix,enterTail,enterPost⟩ :=
    get_token_caller_until_enter prepared.code prepared.entry calledActive callTail
  have ready := get_token_enter_ready prepared.representation prepared.symbols prepared.code enterPost room
    prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate
  have enteredStack : (getTokenEnter (getObjectTokenCall before)).regs .sp=before.regs .sp-2 :=
    (enterPost.registers .sp (by decide)).trans calledStack
  have enteredActive : ¬(fun state => state.ip=118 ∨ halt state) (getTokenEnter (getObjectTokenCall before)) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (88 : Word)≠118) (enterPost.entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) enteredStack caller
  have combined : BiosExecutionPrefix ((fun state => state.ip=118 ∨ halt state)) 2 before
      (getTokenEnter (getObjectTokenCall before)) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append callPrefix enterPrefix
  exact ⟨remaining,by omega,combined,enterTail,ready,enteredStack,enteredActive⟩


-- Actual generic-boundary layer: GetObjectCallerScan


/-- From ONE complete actual READ182 first-caller-return trace, extract its
first GetToken118 segment and the SAME remaining caller trace. The real
CALL/MOV initialization and key-queue induction rule out early READ return.
The token is computed from original DL/input keys; no scanner endpoint,
segmentation, token result, firmware supply or successful post is assumed.
CPU/firmware counts, worlds, guards and ordered events retain the original
execution partition. Initial BIOS preservation and memory resources remain
explicit. List-versus-atom continuation is decided after this segment. -/
theorem get_object_boundary_scan_segment {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (halt) count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+remaining ∧ events=scanEvents++tailEvents ∧ stopped.ip=118 ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      BiosExecutionPrefix (halt) scanCount before stopped world next scanEvents ∧
      BiosExecutionUntil (halt) remaining stopped out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result := by
  have endpoint : (fun state => state.ip=118 ∨ halt state) out := Or.inr (bios_until_stopped run)
  obtain ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,cost,eventOrder,markerRun,guarded,last⟩ :=
    bios_until_first_cut (cut := fun state : State => state.ip=118 ∨ halt state) run endpoint
  obtain ⟨loopCount,entryCost,entryPrefix,loopRun,ready,loopStack,loopActive⟩ :=
    get_object_boundary_loop_entry boundary rep scan code entry room forward cs es ss lower upper fields tableSeparate zero markerRun
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have entered := (get_token_enter_execution prepared.code prepared.entry world).2.2.2.1
  obtain ⟨result,observed,post,loop118,loopCallerActive⟩ :=
    get_token_boundary_scan_until boundary (by omega) assumptions ready rfl entered.entry loopStack loopRun
  have pending : readByteReg (getTokenEnter (getObjectTokenCall before)) .dl=readByteReg before .dl := by
    have enteredPending : readByteReg (getTokenEnter (getObjectTokenCall before)) .dl=
        readByteReg (getObjectTokenCall before) .dl := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [entered.registers .dx (by decide)]
    exact enteredPending.trans prepared.pending
  have originalObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [←pending]
    exact observed
  have first118 : BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents :=
    bios_until_retarget markerRun (fun state hit => Or.inl hit) post.entry
  exact ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,result,cost,eventOrder,post.entry,first118,
    guarded,last,originalObserved⟩


-- Actual generic-boundary layer: GetObjectCallerTokenReturn


/-- ONE complete actual READ182 first-caller-return trace determines its
GetToken result, returned character and real185 continuation. The actual
first118 prefix and all three return instructions are derived from that
same execution. No operational segmentation, observed return suffix,
selected token, finite BIOS supply or successful machine post is a premise.
The remaining caller trace keeps the original worlds and ordered events.
This stops before CMP/JE and covers both atom and list continuations. -/
theorem get_object_boundary_token_return {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (halt) count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+3+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧
      BiosExecutionPrefix (halt) (scanCount+3) before returned world next scanEvents ∧
      BiosExecutionUntil (halt) remaining returned out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      returned.ip=185 ∧ returned.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=40 ↔ result.token=[40]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,suffixCount,stopped,next,scanEvents,tailEvents,firstResult,
      cost,eventOrder,stoppedEntry,scanRun,scanPrefix,callerTail,firstObserved⟩ :=
    get_object_boundary_scan_segment boundary assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  obtain ⟨calledCount,callCost,calledTail⟩ := get_object_token_until_call code entry stoppedEntry scanRun
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  obtain ⟨scanResult,calledObserved,scanPost⟩ := get_token_procedure_scan_backward assumptions
    prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss
    prepared.lower prepared.upper prepared.fields prepared.tableSeparate calledTail
  have ready := scanPost.ready
  have stoppedStack : stopped.regs .sp=before.regs .sp-2 :=
    scanPost.stack.trans (get_object_token_call_registers before).1
  have stoppedZero : readByteReg stopped .bh=0 := by
    have bx := scanPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [bx]
    exact prepared.zero
  obtain ⟨remaining,returnCost,returnPrefix,tail,suffixSteps,returnPost,returnStack,returnActive⟩ :=
    get_token_boundary_until_return boundary (by omega) ready.representation ready.«prefix» ready.destination stoppedZero ready.code scanPost.entry
      ready.cs ready.ss ready.heapSeparate ready.upper stoppedStack callerTail
  obtain ⟨result,fullSteps,fullBios,observed,post,returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_object_token_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero
      scanRun suffixSteps
  have fullPrefix : BiosExecutionPrefix (halt) (scanCount+3) before
      (getTokenReturn stopped) world next scanEvents := by
    simpa only [List.append_nil] using bios_prefix_append scanPrefix returnPrefix
  exact ⟨scanCount,remaining,stopped,getTokenReturn stopped,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,fullPrefix,tail,observed,post,
    returnedEntry,returnedStack,classification,nonempty,lastKey⟩


-- Actual generic-boundary layer: GetObjectCallerDispatch


private theorem strict_getobjectcallerdispatch_read_compare_certificate 
    (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (185+i))++suffix)=
      some (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))),2) := by
  cases suffix <;> rfl

private theorem strict_getobjectcallerdispatch_read_branch_certificate 
    (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (187+i))++suffix)=
      some (.base (.base (.core (.branch .equal (BitVec.ofNat 16 99)))),2) := by
  cases suffix <;> rfl

private theorem getobjectcallerdispatch_read_boundary_cpu_tail {halt : State → Prop} {count : Nat} {original st target out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    {instruction : RuntimeCore.Instruction} {length : Nat}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (decoded : RuntimeCore.decode (fetch st)=some (instruction,length))
    (step : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some target)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=1+remaining ∧ RuntimeCore.Step st target ∧
      BiosExecutionUntil (halt) remaining target out world after events := by
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (reader_boundary_until_nonempty active run) run
  obtain ⟨auxiliary,transition⟩ := first
  have same : middle=target := Option.some.inj (transition.symm.trans (step auxiliary))
  rw [same] at tail
  exact ⟨remaining,by omega,⟨auxiliary,step auxiliary⟩,tail⟩

/-- Actual READ185 CMP /187 JE are extracted from the SAME complete caller
trace. SP guards force both instructions; pinned consumed-prefix decoding
retains the real branch and remaining first-return execution. Neither a
selected branch IP nor a separately observed two-step suffix is assumed. -/
theorem get_object_boundary_until_dispatch {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 4≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=185)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (halt) 2 st (getObjectDispatch st) world world [] ∧
      BiosExecutionUntil (halt) remaining (getObjectDispatch st) out world after events ∧
      ArchitectureCore.Steps 2 st (getObjectDispatch st) ∧
      RuntimeCodeLoaded (getObjectDispatch st) ∧ GetObjectDispatchPost st (getObjectDispatch st) ∧
      (getObjectDispatch st).regs .sp=original.regs .sp := by
  have compareDecoded := strict_getobjectcallerdispatch_read_compare_certificate ((fetch st).drop 2)
  have compareConsumed := fetch_runtime_prefix code 185 2 entry (by decide) (by decide)
  rw [←compareConsumed,List.take_append_drop] at compareDecoded
  have compareStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (getObjectCompare st) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window (instruction := .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40)))))) (length := 2) code 185 2 entry (by decide) (by decide)
    exact strict_getobjectcallerdispatch_read_compare_certificate
  have active := reader_caller_boundary_same_active boundary stack
  obtain ⟨firstCount,firstCost,first,firstTail⟩ := getobjectcallerdispatch_read_boundary_cpu_tail boundary (by omega) compareDecoded compareStep active run
  have compareCode : RuntimeCodeLoaded (getObjectCompare st) := code
  have compareEntry : (getObjectCompare st).ip=187 := by
    change st.ip+2=187
    rw [entry]
    rfl
  have compareStack : (getObjectCompare st).regs .sp=original.regs .sp := stack
  have compareActive := reader_caller_boundary_same_active boundary compareStack
  have branchDecoded := strict_getobjectcallerdispatch_read_branch_certificate ((fetch (getObjectCompare st)).drop 2)
  have branchConsumed := fetch_runtime_prefix compareCode 187 2 compareEntry (by decide) (by decide)
  rw [←branchConsumed,List.take_append_drop] at branchDecoded
  have branchStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (getObjectCompare st)=some (getObjectDispatch st) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window (instruction := .base (.base (.core (.branch .equal (BitVec.ofNat 16 99))))) (length := 2) compareCode 187 2 compareEntry (by decide) (by decide)
    exact strict_getobjectcallerdispatch_read_branch_certificate
  obtain ⟨remaining,secondCost,second,tail⟩ := getobjectcallerdispatch_read_boundary_cpu_tail boundary (by omega) branchDecoded branchStep compareActive firstTail
  have guarded : BiosExecutionPrefix (halt) 2 st (getObjectDispatch st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append (bios_prefix_cpu_one active first world)
      (bios_prefix_cpu_one compareActive second world)
  have full := get_object_dispatch_execution code entry world
  exact ⟨remaining,by omega,guarded,tail,full.1,full.2.2.1,full.2.2.2.1,
    (congrFun full.2.2.2.1.registers .sp).trans stack⟩


-- Actual generic-boundary layer: GetObjectCallerTokenBranch


/-- ONE complete actual READ182 first-caller-return trace yields its first
scanner segment, actual return suffix, actual CMP/JE, computed token and
full semantic branch post. The SAME remaining caller trace starts at288
exactly for token[40], otherwise189. Both branches are retained; no supplied
segmentation, token result, branch IP or successful Intern/List post is
required. Actual worlds/events/counts preserve the original trace partition. -/
theorem get_object_boundary_token_branch {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (halt) count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned middle : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+5+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧ ArchitectureCore.Steps 2 returned middle ∧
      BiosExecutionPrefix (halt) (scanCount+5) before middle world next scanEvents ∧
      BiosExecutionUntil (halt) remaining middle out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      GetObjectTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result ∧
      returned.ip=185 ∧ returned.regs .sp=before.regs .sp ∧ middle.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=40 ↔ result.token=[40]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,dispatchCount,stopped,returned,next,scanEvents,tailEvents,result,
      tokenCost,eventOrder,scanRun,suffixSteps,tokenPrefix,callerTail,observed,post,
      returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_object_boundary_token_return boundary assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  obtain ⟨remaining,dispatchCost,dispatchPrefix,tail,dispatchSteps,dispatchCode,dispatchPost,middleStack⟩ :=
    get_object_boundary_until_dispatch boundary (by omega) post.code returnedEntry returnedStack callerTail
  have branch := get_object_token_dispatch_post post classification dispatchPost dispatchCode
  have fullPrefix : BiosExecutionPrefix (halt) (scanCount+5) before
      (getObjectDispatch returned) world next scanEvents := by
    simpa only [Nat.add_assoc,List.append_nil] using bios_prefix_append tokenPrefix dispatchPrefix
  exact ⟨scanCount,remaining,stopped,returned,getObjectDispatch returned,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,dispatchSteps,fullPrefix,tail,observed,post,branch,
    returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩


/-- Original finite READ resources and ONE arbitrary original first-return
observation derive the actual opening scanner/return/CMP/JE path to288. The
computed scan is aligned by uniqueness; the actual CALL and scanner suffix
preserve original spare bytes. The current reader, its world/events, complete
caller frame and smaller child whole resources are all outputs. No supplied
segmentation, post-CALL RAM, chosen child count/endpoint or successful post. -/
theorem reader_strict_opening_observed_prefix (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {before actual : State} {world after : BiosWorld} {count budget listBudget limit : Nat}
    {value : Ptr} {listEvents actualEvents : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value
      (AssemblyReader.scanEvents readerMachineContext reader result++listEvents) budget)
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (opening : result.token=[40]) (smaller : listBudget≤budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (pre : ReaderMachineEntry reader before world 182)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after actualEvents) :
    ∃ (prefixCount remaining : Nat) (returned child : State) (scanWorld : BiosWorld) (tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧
      actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++tailEvents ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before child world scanWorld (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual scanWorld after tailEvents ∧
      GetObjectReaderPrefixPost reader before returned scanWorld result ∧
      GetObjectDispatchPost returned child ∧
      ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld 288 ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (child.regs .sp).toNat listBudget limit ∧
      ReaderSpareBytes child reader.finish limit ∧ child.regs .sp=before.regs .sp ∧
      scanWorld=(AssemblyReader.scanState readerMachineContext reader result).eval.world := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤budget at allowance
  have resources := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  have separate : limit<(before.regs .sp).toNat-10 := by
    have floor := whole.names.limitFloor
    omega
  obtain ⟨scanCount,remaining,stopped,returned,child,scanWorld,scanEvents,tailEvents,computed,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,childStack,classification,nonempty,lastKey⟩ :=
    get_object_boundary_token_branch (reader_caller_boundary_strict resources.upper) (firmware.assumptions reader) pre.representation.evaluation pre.representation.symbols
      pre.code pre.entry room pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero original
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some computed := by
    rw [←pre.representation.pending,pre.representation.environment]
    exact observed
  have same : computed=result := Option.some.inj (semanticObserved.symm.trans observedScan)
  subst computed
  have prepared := get_object_token_entry_resources pre.representation.evaluation pre.representation.symbols
    pre.code pre.entry pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_object_token_until_call pre.code pre.entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getObjectTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans pre.representation.pending,pre.representation.environment⟩
  have calledSpare : ReaderSpareBytes (getObjectTokenCall before) reader.finish limit :=
    get_object_token_call_spare_bytes spare pre.representation.evaluation.heap.ds pre.cs pre.ss
      (Nat.le_trans (by decide : 514≤522) resources.lower) resources.upper (by omega)
  obtain ⟨scanResult,scanResultObserved,scanCpu,scanBios,actualScanPost,represented,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) (firmware.assumptions reader)
      calledRep prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have scanResultSame : scanResult=result := Option.some.inj (scanResultObserved.symm.trans observedScan)
  subst scanResult
  have callRegs := get_object_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have callContext : tokenReaderContext (getObjectTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,callBx]
  have representedCaller : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) returned scanWorld := by
    simpa only [callContext] using represented
  have representedExact : AssemblyReaderRep (AssemblyReader.scanState readerMachineContext reader result) returned scanWorld := by
    simpa only [context] using representedCaller
  have scanEventsExact : scanEvents=AssemblyReader.scanEvents readerMachineContext reader result := by
    simpa only [callContext,context] using scanTrace
  have destination : (returned.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
    rw [tokenPost.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := tokenPost.tokenRep.bound
    omega
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord returned .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact get_object_token_return_caller_word tokenPost pre.entry pre.ss resources.lower resources.upper above bounded
  have scannerPost : GetObjectReaderPrefixPost reader before returned scanWorld result :=
    ⟨representedCaller,tokenPost.code,returnedEntry,tokenPost.tokenRep,classification,destination,nonempty,returnedStack,
      tokenPost.segments.trans callRegs.2.2.1,
      tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2),
      tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2),
      tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2),
      (tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx,caller⟩
  have childRep := get_object_dispatch_reader_rep representedExact branch.frame
  have childEntry : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld 288 :=
    ⟨childRep,branch.code,(by simpa only [if_pos opening] using branch.entry),
      branch.frame.direction.trans (scannerPost.direction.trans pre.forward),
      (congrFun (branch.frame.segments.trans scannerPost.segments) .cs).trans pre.cs,
      (congrFun (branch.frame.segments.trans scannerPost.segments) .es).trans pre.es,
      (congrFun (branch.frame.segments.trans scannerPost.segments) .ss).trans pre.ss,
      (congrFun branch.frame.registers .bx).trans (scannerPost.bx.trans pre.bx)⟩
  have childWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      output (child.regs .sp).toNat listBudget limit := by
    rw [childStack]
    exact AssemblyReader.reader_whole_resources_scan (context := readerMachineContext) observedScan whole smaller
  have childSpare := get_object_dispatch_spare_bytes returnedSpare branch.frame
  rw [scanEventsExact] at eventOrder prefixRun
  exact ⟨scanCount+5,remaining,returned,child,scanWorld,tailEvents,cost,eventOrder,prefixRun,callerTail,
    scannerPost,branch.frame,childEntry,childWhole,childSpare,childStack,childRep.environment.symm⟩

/-- The actual opening prefix lifts one genuinely uniform list observed IH
to the full READ observed goal. Scanner and list events are joined in their
original order, and both caller frames transport the complete reader return.
List nil/cons backward are still the mutual IH duty. This branch does not
prove general reader backward or full evaluator/GC/fixed-binary refinement;
owner current-only r320 READ entry repair remains needed for Apply integration. -/
theorem reader_strict_opening_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {limit listBudget : Nat} {value : Ptr} {listEvents : List BiosEvent}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (opening : result.token=[40])
    (listCertificate : AssemblyReader.ListStack readerMachineContext
      (AssemblyReader.scanState readerMachineContext reader result) output value listEvents listBudget)
    (listObserved : ReaderListObservedGoal (AssemblyReader.scanState readerMachineContext reader result)
      output limit listBudget value listEvents) :
    ReaderReadObservedGoal reader output limit (AssemblyReader.readStackBudget listBudget) value
      (AssemblyReader.scanEvents readerMachineContext reader result++listEvents) := by
  intro before world whole spare pre count actual next actualEvents original
  have objectCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value listEvents listBudget := by
    rw [opening]
    exact .list listCertificate
  have certificate := AssemblyReader.ReadStack.token observedScan objectCertificate
  obtain ⟨prefixCount,remaining,returned,child,scanWorld,tailEvents,cost,eventOrder,prefixRun,tail,
      scannerPost,dispatchFrame,childEntry,childWhole,childSpare,stack,scanWorldExact⟩ :=
    reader_strict_opening_observed_prefix firmware certificate observedScan opening (Nat.le_max_right _ _)
      whole spare pre original
  have childObserved : BiosExecutionUntil (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual scanWorld next tailEvents := by
    simpa only [stack] using tail
  obtain ⟨listPost,finalSpare,listEventsExact,worldExact,listCpu,listBios⟩ :=
    listObserved child scanWorld childWhole childSpare childEntry remaining actual next tailEvents childObserved
  have context := (reader_machine_entry_context pre).1
  have objectPost : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output returned actual next value := by
    simpa only [context] using get_object_dispatch_reader_post dispatchFrame listPost
  have parentPost := get_object_reader_prefix_return_transport scannerPost objectPost whole.resources.stackUpper
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++listEvents := by
    simpa only [listEventsExact] using eventOrder
  exact ⟨parentPost,finalSpare,eventsExact,worldExact,bios_until_steps original,bios_until_raw original⟩


end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_boundary_until_dispatch
#print axioms SectorLisp.X86.get_token_boundary_until_prefix
#print axioms SectorLisp.X86.get_token_boundary_until_keyboard
#print axioms SectorLisp.X86.get_token_boundary_until_echo_prelude
#print axioms SectorLisp.X86.put_char_boundary_until_entry_witness
#print axioms SectorLisp.X86.putcharcallertail_boundary_output_step
#print axioms SectorLisp.X86.put_char_boundary_until_dispatch
#print axioms SectorLisp.X86.put_char_boundary_until_lf
#print axioms SectorLisp.X86.put_char_boundary_until_return
#print axioms SectorLisp.X86.put_char_boundary_until_cr_prefix
#print axioms SectorLisp.X86.put_char_boundary_until_cr
#print axioms SectorLisp.X86.get_token_boundary_until_echo_single
#print axioms SectorLisp.X86.get_token_boundary_until_echo_cr
#print axioms SectorLisp.X86.get_token_boundary_until_echo
#print axioms SectorLisp.X86.get_token_boundary_until_keyboard_echo
#print axioms SectorLisp.X86.token_stage_boundary_until
#print axioms SectorLisp.X86.get_token_boundary_until_decision
#print axioms SectorLisp.X86.get_token_boundary_until_keyboard_decision
#print axioms SectorLisp.X86.get_token_boundary_until_iteration
#print axioms SectorLisp.X86.get_token_boundary_scan_backward
#print axioms SectorLisp.X86.get_token_boundary_scan_until
#print axioms SectorLisp.X86.get_object_boundary_loop_entry
#print axioms SectorLisp.X86.get_object_boundary_scan_segment
#print axioms SectorLisp.X86.get_object_boundary_token_return
#print axioms SectorLisp.X86.getobjectcallerdispatch_read_boundary_cpu_tail
#print axioms SectorLisp.X86.get_object_boundary_until_dispatch
#print axioms SectorLisp.X86.get_object_boundary_token_branch

#print axioms SectorLisp.X86.reader_strict_opening_observed_prefix
#print axioms SectorLisp.X86.reader_strict_opening_stack_observed_goal
