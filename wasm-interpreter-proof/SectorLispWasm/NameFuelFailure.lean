import SectorLispWasm.NameFailureContext
import SectorLispWasm.NameCorrect

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Exact store after consuming all initially supplied PRINT fuel. Each step
is the existing printTickStore, not a supplied future state or machine run. -/
def printExhaustedStore (env : PrintRuntime) (s : StoreRecord) : Nat → I32 → StoreRecord
  | 0,_ => s
  | fuel+1,steps => printExhaustedStore env (printTickStore env s (fuel+1) steps) fuel (steps+1)

/-- All actual tick updates retain memory and end with fuel0 and exact steps. -/
theorem print_exhausted_state (env : PrintRuntime) (s : StoreRecord) (m : Memory)
    (fuel : Nat) (steps : I32) (state : PrintRuntimeState env fuel steps s m) :
    PrintRuntimeState env 0 (steps+BitVec.ofNat 32 fuel) (printExhaustedStore env s fuel steps) m := by
  induction fuel generalizing s steps with
  | zero => simpa [printExhaustedStore] using state
  | succ fuel ih =>
    have next := ih (printTickStore env s (fuel+1) steps) (steps+1) (state.afterTick (by omega))
    simpa only [printExhaustedStore,name_steps_add] using next

/-- Complete native33 at fuel0 aborts before its guard/load/NUL check. Code,
import and global bindings are concrete initial data; no later run is assumed. -/
theorem name_zero_fuel_failure (env : PrintRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (steps offset registers : I32) (w : HostWorld)
    (abortAddress : Nat) (state : PrintRuntimeState env 0 steps s m)
    (instanceEq : caller.inst=env.inst) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    BrowserFailedExecution b ⟨s,caller,[const32 offset,const32 registers,.basic (.call 33)],w⟩
      ⟨s,w,.abort 1 0⟩ := by
  let entry : Frame := ⟨[.int32 offset,.int32 registers]++nZeros [.i32],env.inst⟩
  let fuelGlobal : Global := {env.fuelTemplate with val := .int32 0}
  have lookup : s.globals[3]?=some fuelGlobal := by
    simpa only [fuelGlobal,show BitVec.ofNat 32 0=(0 : I32) by decide +kernel] using state.fuelLookup
  have tickBody := tick_zero_body_abort s ⟨[],env.inst⟩ 3 env.requireAddress abortAddress fuelGlobal
    env.fuelBinding lookup rfl env.requireBinding (by rw [state.funcs];exact env.requireClosure)
    abortBinding (by rw [state.funcs];exact abortClosure)
  have tickCall := call_native_abort_path s entry env.inst 6 env.tickAddress [] [] [] GuardBody.tickBody []
    1 0 env.tickBinding (by rw [state.funcs];exact env.tickClosure) rfl tickBody
  have body : AbortPath s entry (toEList PrintBody.name) 1 0 := by
    simpa only [PrintBody.name,toEList,List.map_append,List.map_cons,List.map_nil,
      vToEList,List.nil_append,List.append_assoc] using
      tickCall.append (toEList (PrintBody.nameGuard++PrintBody.nameLoad++PrintBody.nameCheck++PrintBody.nameRecurse))
  have called := call_native_abort_path s caller env.inst 33 env.nameAddress [.i32,.i32] [.i32] [.i32]
    PrintBody.name [.int32 offset,.int32 registers] 1 0
    (by rw [instanceEq];exact env.nameBinding) (by rw [state.funcs];exact env.nameClosure) rfl body
  exact called.failed_execution b w

/-- Every finite stored non-NUL name whose native33 ticks exceed initial fuel
reaches abort1/0 after printing exactly its first fuel name bytes. All preceding
native calls, ticks, byte/events and saved frames are constructed by induction;
no recursive failure path, future store or source certificate is an input.
Output/event capacities exclude competing host failures for those prefixes. -/
theorem name_recursive_fuel_failure (env : PrintRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (name : List X86.Byte) (w : HostWorld)
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (state : PrintRuntimeState env fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name,byte≠0)
    (atom : offset+name.length<32768) (capacity : offset+name.length+1≤lengthMem m)
    (exhaustion : fuel≤name.length) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨printExhaustedStore env s fuel steps,nameWorld w (name.take fuel),.abort 1 0⟩ := by
  induction name generalizing s caller fuel steps offset registers w with
  | nil =>
    have zero : fuel=0 := by simpa using exhaustion
    subst fuel
    simpa [printExhaustedStore,nameWorld] using name_zero_fuel_failure env b s caller m steps
      (BitVec.ofNat 32 offset) (registerWord registers) w abortAddress state instanceEq abortBinding abortClosure
  | cons byte name ih =>
    cases fuel with
    | zero =>
      simpa [printExhaustedStore,nameWorld] using name_zero_fuel_failure env b s caller m steps
        (BitVec.ofNat 32 offset) (registerWord registers) w abortAddress state instanceEq abortBinding abortClosure
    | succ fuel =>
      have positive : 0<fuel+1 := by omega
      have address : (BitVec.ofNat 32 offset).toNat=offset := Nat.mod_eq_of_lt (by omega)
      let s1 := printTickStore env s (fuel+1) steps
      let entry : Frame := {inst := env.inst,locs := [.int32 (BitVec.ofNat 32 offset),
        .int32 (registerWord registers),.int32 (BitVec.ofNat 32 0)]}
      let ready := setLocalFrame entry 2 (.int32 (extendedByte byte))
      let w1 := characterWorld w (extendedByte byte)
      have state1 : PrintRuntimeState env fuel (steps+1) s1 m := by
        simpa only [Nat.add_sub_cancel] using state.afterTick positive
      have head := stored.head
      have savedOffset : ready.locs[0]?=some (.int32 (BitVec.ofNat 32 offset)) := by simp [ready,entry,setLocalFrame]
      have savedRegisters : ready.locs[1]?=some (.int32 (registerWord registers)) := by simp [ready,entry,setLocalFrame]
      have savedByte : ready.locs[2]?=some (.int32 (extendedByte byte)) := by simp [ready,entry,setLocalFrame]
      have nonzeroWord : extendedByte byte≠BitVec.ofNat 32 0 := by
        intro zero
        exact nonzero byte (by simp) (extended_byte_injective byte 0 zero)
      have first := name_native_prefix env s caller m (fuel+1) steps (BitVec.ofNat 32 offset)
        (registerWord registers) state positive instanceEq (by rw [address];omega) (by rw [address];omega)
      have first' : ReduceTrans
          (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)])
          (s1,caller,[.local 1 ready [.label 1 [] (toEList (PrintBody.nameCheck++PrintBody.nameRecurse))]]) := by
        simpa only [s1,ready,entry,address,head] using first
      have args := name_nonzero_arguments s1 ready (BitVec.ofNat 32 offset) (registerWord registers)
        (extendedByte byte) savedOffset savedRegisters savedByte nonzeroWord
      have prepare := first'.trans (reduceTrans_native_context args caller 1)
      obtain ⟨prepareActs,prepareRun,_⟩ := browser_run_of_reduceTrans prepare b w
      have requests : AssemblyPrinter.nameRequests browserPrintContext (byte::name)=
          AssemblyPrinter.characterRequests browserPrintContext byte++AssemblyPrinter.nameRequests browserPrintContext name := rfl
      have charLength : (characterBytes (extendedByte byte)).length=
          (AssemblyPrinter.characterRequests browserPrintContext byte).length := by
        rw [character_request_bytes,List.length_map]
      have totalOutput := outputRoom
      have totalEvents := eventRoom
      rw [requests,List.length_append] at totalOutput totalEvents
      obtain ⟨putActs,putRun⟩ := put_correct env.toPutRuntime b s1 ready w (registerWord registers)
        (extendedByte byte) rfl state1.funcs noMutations
        (by rw [charLength];omega) (by rw [charLength];omega)
      rw [put_registers_refine] at putRun
      have putWithOffset := browser_run_append
        (browser_run_values putRun [.int32 (BitVec.ofNat 32 offset+1)]) [.basic (.call 33)]
      have nextWord : BitVec.ofNat 32 offset+1=BitVec.ofNat 32 (offset+1) := by
        change BitVec.ofNat 32 offset+BitVec.ofNat 32 1=_
        rw [←BitVec.ofNat_add]
      have putExpanded : BrowserRun b putActs
          ⟨s1,ready,[const32 (BitVec.ofNat 32 offset+1),const32 (registerWord registers),
            const32 (extendedByte byte),.basic (.call 32),.basic (.call 33)],w⟩
          ⟨s1,ready,[const32 (BitVec.ofNat 32 (offset+1)),
            const32 (registerWord (AssemblyPrinter.putCharacter registers byte)),.basic (.call 33)],w1⟩ := by
        simpa only [appendBrowserConfig,valuesBrowserConfig,vToEList,List.map_cons,List.map_nil,
          List.cons_append,List.nil_append,const32,nextWord,w1] using putWithOffset
      have tailOutput : w1.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤262144 := by
        dsimp only [w1,characterWorld,hitWorld]
        simp only [List.length_append,charLength]
        omega
      have tailEvents : w1.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤524288 := by
        dsimp only [w1,characterWorld,hitWorld]
        simp only [List.length_append,List.length_map,charLength]
        omega
      have child := ih (s := s1) (caller := ready) (fuel := fuel) (steps := steps+1) (offset := offset+1)
        (registers := AssemblyPrinter.putCharacter registers byte) (w := w1) state1 rfl stored.tail
        (by intro x hx;exact nonzero x (by simp [hx]))
        (by simp only [List.length_cons] at atom;omega)
        (by simp only [List.length_cons] at capacity;omega)
        (by simp only [List.length_cons] at exhaustion;omega) noMutations tailOutput tailEvents
      have failed := (((child.before putExpanded).label 1 []).native caller 1).before prepareRun
      simpa only [printExhaustedStore,List.take_succ_cons,nameWorld,s1,w1] using failed

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_exhausted_state
#print axioms SectorLisp.WasmBridge.name_zero_fuel_failure
#print axioms SectorLisp.WasmBridge.name_recursive_fuel_failure
