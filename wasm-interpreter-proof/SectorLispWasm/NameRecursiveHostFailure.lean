import SectorLispWasm.NameFuelFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Exact store after an explicit prefix of actual PRINT ticks. -/
def printPrefixStore (env : PrintRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) : Nat → StoreRecord
  | 0 => s
  | count+1 => printPrefixStore env (printTickStore env s fuel steps) (fuel-1) (steps+1) count

/-- The first failing character's exact observation. CR fails on its first
byte/event: LF, packed register arithmetic and recursive native33 do not resume. -/
def nameHostFault (event : Bool) (s : StoreRecord) (w : HostWorld) (byte : X86.Byte) : HostFaultObservation :=
  let value:=extendedByte byte
  let hit:=hitWorld w (if value=13 then 38 else 39)
  if event then ⟨s,emittedWorld hit value,.eventLimit⟩
  else ⟨s,{hit with output:=w.output++[value]},.outputLimit⟩

/-- Every stored finite name prefix executes its actual native33 ticks and
successful characters before the next byte reaches a concrete output/event
limit. All suspended name frames, constant offsets, byte/events and exact store
survive. Initial resource/memory and no-mutation duties are explicit; no supplied
child failure, future run or synthetic return. This covers these limits, not all
PRINT/GC/host failures or initialized whole-interpreter reachability. -/
theorem name_recursive_host_limit_failure (env : PrintRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (printed : List X86.Byte) (byte : X86.Byte)
    (tail : List X86.Byte) (w : HostWorld) (event : Bool)
    (state : PrintRuntimeState env fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tail))
    (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+1≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld w printed).events.length
      else 262144≤(nameWorld w printed).output.length) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      (nameHostFault event (printPrefixStore env s fuel steps (printed.length+1)) (nameWorld w printed) byte) := by
  induction printed generalizing s caller fuel steps offset registers w with
  | nil =>
    have positive : 0<fuel := by simp only [List.length_nil] at enough;omega
    have address : (BitVec.ofNat 32 offset).toNat=offset := Nat.mod_eq_of_lt (by omega)
    let s1:=printTickStore env s fuel steps
    let entry : Frame:={inst:=env.inst,locs:=[.int32 (BitVec.ofNat 32 offset),.int32 (registerWord registers),.int32 (BitVec.ofNat 32 0)]}
    let ready:=setLocalFrame entry 2 (.int32 (extendedByte byte))
    have state1 : PrintRuntimeState env (fuel-1) (steps+1) s1 m:=state.afterTick positive
    have head : memoryView m.data offset=byte := by simpa using stored.head
    have nonzeroWord : extendedByte byte≠BitVec.ofNat 32 0 := by
      intro zero;exact nonzero byte (by simp) (extended_byte_injective byte 0 zero)
    have first:=name_native_prefix env s caller m fuel steps (BitVec.ofNat 32 offset) (registerWord registers)
      state positive instanceEq (by rw [address];simpa using atom) (by rw [address];simpa using capacity)
    have first' : ReduceTrans
        (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)])
        (s1,caller,[.local 1 ready [.label 1 [] (toEList (PrintBody.nameCheck++PrintBody.nameRecurse))]]) := by
      simpa only [s1,ready,entry,address,head] using first
    have args:=name_nonzero_arguments s1 ready (BitVec.ofNat 32 offset) (registerWord registers) (extendedByte byte)
      (by simp [ready,entry,setLocalFrame]) (by simp [ready,entry,setLocalFrame])
      (by simp [ready,entry,setLocalFrame]) nonzeroWord
    obtain ⟨actions,prepareRun,_⟩:=browser_run_of_reduceTrans (first'.trans (reduceTrans_native_context args caller 1)) b w
    have failed : BrowserFailedExecution b
        ⟨s1,ready,[const32 (registerWord registers),const32 (extendedByte byte),.basic (.call 32)],w⟩
        (nameHostFault event s1 w byte) := by
      cases event with
      | false =>
        exact put_output_limit_failure env.toPutRuntime b s1 ready w (registerWord registers) (extendedByte byte)
          rfl state1.funcs (by simpa [nameWorld] using full)
      | true =>
        exact put_event_limit_failure env.toPutRuntime b s1 ready w (registerWord registers) (extendedByte byte)
          rfl state1.funcs (by simp [AssemblyPrinter.nameRequests] at outputRoom;omega)
          (by simpa [nameWorld] using full) noMutations
    have expanded:=((failed.values [.int32 (BitVec.ofNat 32 offset+1)]).append [.basic (.call 33)])
    have wrapped:=((expanded.label 1 []).native caller 1).before prepareRun
    simpa only [nameHostFault,printPrefixStore,List.length_nil,Nat.zero_add,Nat.add_zero,nameWorld,
      s1,appendBrowserConfig,valuesBrowserConfig,vToEList,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,const32] using wrapped
  | cons first printed ih =>
    have positive : 0<fuel := by simp only [List.length_cons] at enough;omega
    have address : (BitVec.ofNat 32 offset).toNat=offset := Nat.mod_eq_of_lt (by omega)
    let s1:=printTickStore env s fuel steps
    let entry : Frame:={inst:=env.inst,locs:=[.int32 (BitVec.ofNat 32 offset),.int32 (registerWord registers),.int32 (BitVec.ofNat 32 0)]}
    let ready:=setLocalFrame entry 2 (.int32 (extendedByte first))
    let w1:=characterWorld w (extendedByte first)
    have state1 : PrintRuntimeState env (fuel-1) (steps+1) s1 m:=state.afterTick positive
    have head : memoryView m.data offset=first := by simpa using stored.head
    have nonzeroWord : extendedByte first≠BitVec.ofNat 32 0 := by
      intro zero;exact nonzero first (by simp) (extended_byte_injective first 0 zero)
    have firstRun:=name_native_prefix env s caller m fuel steps (BitVec.ofNat 32 offset) (registerWord registers)
      state positive instanceEq (by rw [address];simp only [List.length_cons] at atom;omega)
      (by rw [address];simp only [List.length_cons] at capacity;omega)
    have first' : ReduceTrans
        (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)])
        (s1,caller,[.local 1 ready [.label 1 [] (toEList (PrintBody.nameCheck++PrintBody.nameRecurse))]]) := by
      simpa only [s1,ready,entry,address,head] using firstRun
    have args:=name_nonzero_arguments s1 ready (BitVec.ofNat 32 offset) (registerWord registers) (extendedByte first)
      (by simp [ready,entry,setLocalFrame]) (by simp [ready,entry,setLocalFrame])
      (by simp [ready,entry,setLocalFrame]) nonzeroWord
    obtain ⟨actions,prepareRun,_⟩:=browser_run_of_reduceTrans (first'.trans (reduceTrans_native_context args caller 1)) b w
    have requests : AssemblyPrinter.nameRequests browserPrintContext (first::printed)=
      AssemblyPrinter.characterRequests browserPrintContext first++AssemblyPrinter.nameRequests browserPrintContext printed:=rfl
    have charLength : (characterBytes (extendedByte first)).length=
      (AssemblyPrinter.characterRequests browserPrintContext first).length := by rw [character_request_bytes,List.length_map]
    have totalOutput:=outputRoom;have totalEvents:=eventRoom
    rw [requests,List.length_append] at totalOutput totalEvents
    obtain ⟨putActs,putRun⟩:=put_correct env.toPutRuntime b s1 ready w (registerWord registers) (extendedByte first)
      rfl state1.funcs noMutations (by rw [charLength];split at totalOutput <;> omega) (by rw [charLength];omega)
    rw [put_registers_refine] at putRun
    have putWithOffset:=browser_run_append (browser_run_values putRun [.int32 (BitVec.ofNat 32 offset+1)]) [.basic (.call 33)]
    have nextWord : BitVec.ofNat 32 offset+1=BitVec.ofNat 32 (offset+1) := by
      change BitVec.ofNat 32 offset+BitVec.ofNat 32 1=_;rw [←BitVec.ofNat_add]
    have expanded : BrowserRun b putActs
        ⟨s1,ready,[const32 (BitVec.ofNat 32 offset+1),const32 (registerWord registers),
          const32 (extendedByte first),.basic (.call 32),.basic (.call 33)],w⟩
        ⟨s1,ready,[const32 (BitVec.ofNat 32 (offset+1)),
          const32 (registerWord (AssemblyPrinter.putCharacter registers first)),.basic (.call 33)],w1⟩ := by
      simpa only [appendBrowserConfig,valuesBrowserConfig,vToEList,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,const32,nextWord,w1] using putWithOffset
    have tailOutput : w1.output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
        (if event then 1 else 0)≤262144 := by
      dsimp only [w1,characterWorld,hitWorld];simp only [List.length_append,charLength];omega
    have tailEvents : w1.events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288 := by
      dsimp only [w1,characterWorld,hitWorld];simp only [List.length_append,List.length_map,charLength];omega
    have child:=ih (s:=s1) (caller:=ready) (fuel:=fuel-1) (steps:=steps+1) (offset:=offset+1)
      (registers:=AssemblyPrinter.putCharacter registers first) (w:=w1) state1 rfl stored.tail
      (by intro ch hc;exact nonzero ch (by simp [hc]))
      (by simp only [List.length_cons] at atom;omega)
      (by simp only [List.length_cons] at capacity;omega)
      (by simp only [List.length_cons] at enough;omega) noMutations tailOutput tailEvents full
    have wrapped:=(((child.before expanded).label 1 []).native caller 1).before prepareRun
    simpa only [printPrefixStore,List.length_cons,nameWorld,s1,w1] using wrapped


/-- Exact ticks retain memory and end with the precise fuel/step globals. -/
theorem print_prefix_state (env : PrintRuntime) (s : StoreRecord) (m : Memory)
    (fuel used : Nat) (steps : I32) (enough : used≤fuel)
    (state : PrintRuntimeState env fuel steps s m) :
    PrintRuntimeState env (fuel-used) (steps+BitVec.ofNat 32 used)
      (printPrefixStore env s fuel steps used) m := by
  induction used generalizing s fuel steps with
  | zero => simpa [printPrefixStore] using state
  | succ used ih =>
    have positive : 0<fuel := by omega
    have next:=ih (printTickStore env s fuel steps) (fuel-1) (steps+1) (by omega) (state.afterTick positive)
    have count : fuel-1-used=fuel-(used+1) := by omega
    rw [count,name_steps_add] at next
    exact next

/-- Arbitrarily many successful name characters precede the actual output
exception; their I/O/ticks and every suspended native33 continuation survive. -/
theorem name_recursive_output_limit_failure (env : PrintRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (printed : List X86.Byte) (byte : X86.Byte)
    (tail : List X86.Byte) (w : HostWorld)
    (state : PrintRuntimeState env fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tail))
    (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+1≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : 262144≤(nameWorld w printed).output.length) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      (nameHostFault false (printPrefixStore env s fuel steps (printed.length+1)) (nameWorld w printed) byte) := by
  exact name_recursive_host_limit_failure env b s caller m fuel steps offset registers printed byte tail w false
    state instanceEq stored nonzero atom capacity enough noMutations (by simpa using outputRoom) eventRoom full

/-- Arbitrary successful name prefixes precede the actual event exception.
The failing byte/event is appended; LF/register/tail continuations remain pending. -/
theorem name_recursive_event_limit_failure (env : PrintRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (printed : List X86.Byte) (byte : X86.Byte)
    (tail : List X86.Byte) (w : HostWorld)
    (state : PrintRuntimeState env fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tail))
    (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+1≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+1≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : 524288≤(nameWorld w printed).events.length) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      (nameHostFault true (printPrefixStore env s fuel steps (printed.length+1)) (nameWorld w printed) byte) := by
  exact name_recursive_host_limit_failure env b s caller m fuel steps offset registers printed byte tail w true
    state instanceEq stored nonzero atom capacity enough noMutations (by simpa using outputRoom) eventRoom full

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_recursive_host_limit_failure

#print axioms SectorLisp.WasmBridge.print_prefix_state
#print axioms SectorLisp.WasmBridge.name_recursive_output_limit_failure
#print axioms SectorLisp.WasmBridge.name_recursive_event_limit_failure
