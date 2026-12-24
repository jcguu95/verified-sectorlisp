import SectorLispWasm.PrintListCases

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- A finite atom PRINT derivation provides the represented atom-window bound. -/
theorem PrintMemory.atom_bound {semantic : AssemblyLisp.EvalState} {names : X86.SymbolNames} {m : Memory}
    (memory : PrintMemory semantic names m) {offset : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest}
    (source : AssemblyPrinter.PrintObject browserPrintContext semantic names (.atom offset) registers out requests) :
    offset < 32768 := by
  cases source with
  | atom lookup _ => have bound := memory.nameBound offset _ lookup; omega

/-- General dotted-list case; source induction supplies the actual head and atom-tail simulations. -/
theorem print_dotted_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index tailOffset : Nat) (head : Ptr) (marker : X86.Byte) (registers middle tailOut : AssemblyPrinter.PrintRegisters)
    (headRequests tailRequests : List X86.TeletypeRequest) (headCost tailCost : Nat)
    (found : semantic.data.heap index = some (head,.atom tailOffset))
    (atom : tailOffset < 32768) (nonzero : tailOffset ≠ 0)
    (headSim : PrintSimulation env b semantic.data.next m (objectPrintCode head
      (AssemblyPrinter.putCharacter registers marker)) middle headRequests headCost)
    (tailSim : PrintSimulation env b semantic.data.next m (objectPrintCode (.atom tailOffset)
      (AssemblyPrinter.putCharacter middle 249)) tailOut tailRequests tailCost) :
    PrintSimulation env b semantic.data.next m (listPrintCode index marker registers)
      (AssemblyPrinter.putCharacter tailOut 41)
      (AssemblyPrinter.characterRequests browserPrintContext marker ++ headRequests ++
        AssemblyPrinter.characterRequests browserPrintContext 249 ++ tailRequests ++
        AssemblyPrinter.characterRequests browserPrintContext 41) (headCost+tailCost+1) := by
  refine ⟨by omega,?_⟩
  intro fuel steps s caller w state instEq enough noMutations outRoom eventRoom
  simp only [List.length_append,print_character_249_length,print_character_41_length] at outRoom eventRoom
  obtain ⟨headActs,s1,w1,headRun,state1,headEffects,headFrame⟩ := print_head_phase env b semantic names m memory index head
    (.atom tailOffset) marker registers middle headRequests headCost (1+tailRequests.length+1) fuel steps s caller w found headSim
    state instEq (by omega) noMutations (by omega) (by omega)
  let ready := listPrintAfterHead env index marker registers middle head (.atom tailOffset)
  let w2 := characterWorld (hitWorld w1 37) (extendedByte 249)
  have beforeTail := (PrintEffects.hit w1 37).trans (PrintEffects.character (hitWorld w1 37) 249)
  have outTailPlus : w2.output.length+tailRequests.length+1 ≤ 262144 := by
    change (characterWorld (hitWorld w1 37) (extendedByte 249)).output.length+tailRequests.length+1 ≤ _
    rw [beforeTail.output_length,headEffects.output_length]
    simp only [List.nil_append,List.length_append,print_character_249_length]
    omega
  have eventTailPlus : w2.events.length+tailRequests.length+1 ≤ 524288 := by
    change (characterWorld (hitWorld w1 37) (extendedByte 249)).events.length+tailRequests.length+1 ≤ _
    rw [beforeTail.events_length,headEffects.events_length]
    simp only [List.nil_append,List.length_append,print_character_249_length]
    omega
  obtain ⟨childActs,s',w',child,finalState,tailEffects,tailFrame⟩ := tailSim.2 (fuel-(headCost+1))
    (steps+BitVec.ofNat 32 (headCost+1)) s1 ready w2 state1 rfl (by omega)
    (beforeTail.mutations.trans (headEffects.mutations.trans noMutations)) (by omega) (by omega)
  have outStart : w1.output.length+1 ≤ 262144 := by
    rw [headEffects.output_length]
    simp only [List.length_append]
    omega
  have eventStart : w1.events.length+1 ≤ 524288 := by
    rw [headEffects.events_length]
    simp only [List.length_append]
    omega
  have outFinal : w'.output.length+1 ≤ 262144 := by
    rw [tailEffects.output_length]
    exact outTailPlus
  have eventFinal : w'.events.length+1 ≤ 524288 := by
    rw [tailEffects.events_length]
    exact eventTailPlus
  have wordNat : (runtimeWord (.atom tailOffset)).toNat = tailOffset := by
    rw [runtimeWord_toNat (show Encodable (.atom tailOffset) from atom)]
    rfl
  have wordNonzero : runtimeWord (.atom tailOffset) ≠ BitVec.ofNat 32 0 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    rw [wordNat] at equal
    exact nonzero equal
  obtain ⟨tailActs,tailRun⟩ := list_dotted_suffix env.toPutRuntime b s1 s' caller ready (runtimeWord (.atom tailOffset))
    middle tailOut w1 w' childActs rfl state1.funcs finalState.funcs
    (list_print_saved_tail env index marker registers middle head (.atom tailOffset)) (by rw [wordNat]; exact atom)
    wordNonzero (list_print_saved_middle env index marker registers middle head (.atom tailOffset))
    (headEffects.mutations.trans noMutations)
    (tailEffects.mutations.trans (beforeTail.mutations.trans (headEffects.mutations.trans noMutations)))
    outStart eventStart outFinal eventFinal child
  have fuelEq : fuel-(headCost+1)-tailCost = fuel-(headCost+tailCost+1) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (headCost+1)+BitVec.ofNat 32 tailCost =
      steps+BitVec.ofNat 32 (headCost+tailCost+1) := by
    rw [print_steps_compose,show headCost+1+tailCost = headCost+tailCost+1 by omega]
  rw [fuelEq,stepsEq] at finalState
  have allEffects := ((headEffects.trans beforeTail).trans tailEffects).trans (PrintEffects.character w' 41)
  refine ⟨headActs ++ tailActs,s',characterWorld w' (extendedByte 41),browser_run_trans headRun tailRun,finalState,?_,headFrame.trans tailFrame⟩
  simpa only [List.nil_append] using allEffects

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.PrintMemory.atom_bound
#print axioms SectorLisp.WasmBridge.print_dotted_simulation
