import SectorLispWasm.PrintFrame

namespace SectorLisp.WasmBridge
open Wasm

/-- Complete actual native name execution by byte-list induction, including every recursive call.
The whole finite name, its NUL, resources and concrete bindings are explicit premises. -/
theorem name_correct_frame (env : PrintRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+1 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],nameWorld w name⟩ ∧
      PrintRuntimeState env (fuel-(name.length+1)) (steps+BitVec.ofNat 32 (name.length+1)) s' m ∧ s'.globals[1]? = s.globals[1]? ∧ PrintStoreFrame s s' := by
  induction name generalizing s caller fuel steps offset registers w with
  | nil =>
    have address : (BitVec.ofNat 32 offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
    obtain ⟨run,state1⟩ := name_empty_refines env s caller m fuel steps (BitVec.ofNat 32 offset)
      registers state (by simp only [List.length_nil] at enoughFuel; omega) instanceEq
      (by rw [address]; simpa using atom) (by rw [address]; simpa using capacity)
      (by rw [address]; simpa using stored.nul)
    obtain ⟨acts,path,_⟩ := browser_run_of_reduceTrans run b w
    exact ⟨acts,_,path,state1,print_tick_count env s fuel steps,PrintStoreFrame.tick env s fuel steps⟩
  | cons byte name ih =>
    have positive : 0 < fuel := by simp only [List.length_cons] at enoughFuel; omega
    have address : (BitVec.ofNat 32 offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
    let s1 := printTickStore env s fuel steps
    let entry : Frame := {inst := env.inst,locs := [.int32 (BitVec.ofNat 32 offset),
      .int32 (registerWord registers),.int32 (BitVec.ofNat 32 0)]}
    let ready := setLocalFrame entry 2 (.int32 (extendedByte byte))
    let w1 := characterWorld w (extendedByte byte)
    have state1 : PrintRuntimeState env (fuel-1) (steps+1) s1 m := state.afterTick positive
    have head := stored.head
    have savedOffset : ready.locs[0]? = some (.int32 (BitVec.ofNat 32 offset)) := by simp [ready,entry,setLocalFrame]
    have savedRegisters : ready.locs[1]? = some (.int32 (registerWord registers)) := by simp [ready,entry,setLocalFrame]
    have savedByte : ready.locs[2]? = some (.int32 (extendedByte byte)) := by simp [ready,entry,setLocalFrame]
    have nonzeroWord : extendedByte byte ≠ BitVec.ofNat 32 0 := by
      intro zero
      exact nonzero byte (by simp) (extended_byte_injective byte 0 zero)
    have first := name_native_prefix env s caller m fuel steps (BitVec.ofNat 32 offset)
      (registerWord registers) state positive instanceEq (by rw [address]; omega) (by rw [address]; omega)
    have first' : ReduceTrans
        (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)])
        (s1,caller,[.local 1 ready [.label 1 [] (toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))]]) := by
      simpa only [s1,ready,entry,address,head] using first
    have args := name_nonzero_arguments s1 ready (BitVec.ofNat 32 offset) (registerWord registers)
      (extendedByte byte) savedOffset savedRegisters savedByte nonzeroWord
    have prepare := first'.trans (reduceTrans_native_context args caller 1)
    obtain ⟨prepareActs,prepareRun,_⟩ := browser_run_of_reduceTrans prepare b w
    have requests : AssemblyPrinter.nameRequests browserPrintContext (byte::name) =
        AssemblyPrinter.characterRequests browserPrintContext byte ++
          AssemblyPrinter.nameRequests browserPrintContext name := rfl
    have charLength : (characterBytes (extendedByte byte)).length =
        (AssemblyPrinter.characterRequests browserPrintContext byte).length := by
      rw [character_request_bytes,List.length_map]
    have totalOutput := outputRoom
    have totalEvents := eventRoom
    rw [requests,List.length_append] at totalOutput totalEvents
    obtain ⟨putActs,putRun⟩ := put_correct env.toPutRuntime b s1 ready w (registerWord registers)
      (extendedByte byte) rfl state1.funcs noMutations
      (by rw [charLength]; omega) (by rw [charLength]; omega)
    rw [put_registers_refine] at putRun
    have putWithOffset := browser_run_append
      (browser_run_values putRun [.int32 (BitVec.ofNat 32 offset+1)]) [.basic (.call 33)]
    have nextWord : BitVec.ofNat 32 offset+1 = BitVec.ofNat 32 (offset+1) := by
      change BitVec.ofNat 32 offset+BitVec.ofNat 32 1 = _
      rw [← BitVec.ofNat_add]
    have putExpanded : BrowserRun b putActs
        ⟨s1,ready,[const32 (BitVec.ofNat 32 offset+1),const32 (registerWord registers),
          const32 (extendedByte byte),.basic (.call 32),.basic (.call 33)],w⟩
        ⟨s1,ready,[const32 (BitVec.ofNat 32 (offset+1)),
          const32 (registerWord (AssemblyPrinter.putCharacter registers byte)),.basic (.call 33)],w1⟩ := by
      simpa only [appendBrowserConfig,valuesBrowserConfig,vToEList,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,const32,nextWord,w1] using putWithOffset
    have tailOutput : w1.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144 := by
      dsimp only [w1,characterWorld,hitWorld]
      simp only [List.length_append,charLength]
      omega
    have tailEvents : w1.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288 := by
      dsimp only [w1,characterWorld,hitWorld]
      simp only [List.length_append,List.length_map,charLength]
      omega
    obtain ⟨childActs,s',childRun,childState,childCount,childFrame⟩ := ih (s := s1) (caller := ready) (fuel := fuel-1)
      (steps := steps+1) (offset := offset+1) (registers := AssemblyPrinter.putCharacter registers byte)
      (w := w1) state1 rfl stored.tail (by intro x hx; exact nonzero x (by simp [hx]))
      (by simp only [List.length_cons] at atom; omega)
      (by simp only [List.length_cons] at capacity; omega)
      (by simp only [List.length_cons] at enoughFuel; omega) noMutations tailOutput tailEvents
    have both := browser_run_trans putExpanded childRun
    have wrapped := browser_run_native (browser_run_label both 1 []) caller 1
    have wrapped' : BrowserRun b (putActs ++ childActs)
        ⟨s1,caller,[.local 1 ready [.label 1 []
          [const32 (BitVec.ofNat 32 offset+1),const32 (registerWord registers),
            const32 (extendedByte byte),.basic (.call 32),.basic (.call 33)]]],w⟩
        ⟨s',caller,[.local 1 ready [.label 1 []
          [const32 (registerWord (AssemblyPrinter.nameRegisters name
            (AssemblyPrinter.putCharacter registers byte)))]]],nameWorld w1 name⟩ := wrapped
    have finish : ReduceTuple
        (s',caller,[.local 1 ready [.label 1 []
          [const32 (registerWord (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers byte)))]]])
        (s',caller,[.local 1 ready
          [const32 (registerWord (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers byte)))]]) :=
      Reduce.local (.simple (.labelConst rfl))
    have returnStep : ReduceTuple
        (s',caller,[.local 1 ready
          [const32 (registerWord (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers byte)))]])
        (s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers byte)))]) :=
      .simple (.localConst rfl rfl)
    have path := BrowserRun.tail (BrowserRun.tail (browser_run_trans prepareRun wrapped') (.internal finish))
      (.internal returnStep)
    have fuelEqual : fuel-1-(name.length+1) = fuel-((byte::name).length+1) := by
      simp only [List.length_cons]; omega
    have stepsEqual : steps+1+BitVec.ofNat 32 (name.length+1) =
        steps+BitVec.ofNat 32 ((byte::name).length+1) := by
      rw [name_steps_add]; rfl
    rw [fuelEqual,stepsEqual] at childState
    exact ⟨_,s',path,childState,childCount.trans (print_tick_count env s fuel steps),(PrintStoreFrame.tick env s fuel steps).trans childFrame⟩

/-- The original name-correctness interface follows from the stronger frame theorem. -/
theorem name_correct (env : PrintRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+1 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],nameWorld w name⟩ ∧
      PrintRuntimeState env (fuel-(name.length+1)) (steps+BitVec.ofNat 32 (name.length+1)) s' m := by
  obtain ⟨acts,s',run,finalState,_,_⟩ := name_correct_frame env b s caller m fuel steps offset registers name w
    state instanceEq stored nonzero atom capacity enoughFuel noMutations outputRoom eventRoom
  exact ⟨acts,s',run,finalState⟩

/-- Full native name execution realizes exact original requests and register results. -/
theorem name_refines (env : PrintRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : PrintRuntimeState env fuel steps s m)
    (instanceEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enoughFuel : name.length+1 ≤ fuel)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s' w', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],w'⟩ ∧
      PrintRuntimeState env (fuel-(name.length+1)) (steps+BitVec.ofNat 32 (name.length+1)) s' m ∧
      w'.output = w.output ++ (AssemblyPrinter.nameRequests browserPrintContext name).map (fun r => extendedByte r.character) ∧
      w'.events = w.events ++ (AssemblyPrinter.nameRequests browserPrintContext name).map projectedRequest ∧
      w'.keys = w.keys ∧ w'.position = w.position ∧ w'.mutations = w.mutations := by
  obtain ⟨acts,s',run,finalState⟩ := name_correct env b s caller m fuel steps offset registers name w
    state instanceEq stored nonzero atom capacity enoughFuel noMutations outputRoom eventRoom
  exact ⟨acts,s',nameWorld w name,run,finalState,name_world_observations w name⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_correct
#print axioms SectorLisp.WasmBridge.name_refines

#print axioms SectorLisp.WasmBridge.name_correct_frame
