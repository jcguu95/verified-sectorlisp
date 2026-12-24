import SectorLispWasm.PrintHeadPhase

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- General proper-list case; the head simulation is supplied by the source induction. -/
theorem print_proper_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index : Nat) (head : Ptr) (marker : X86.Byte) (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index = some (head,.atom 0))
    (headSim : PrintSimulation env b semantic.data.next m (objectPrintCode head
      (AssemblyPrinter.putCharacter registers marker)) middle headRequests headCost) :
    PrintSimulation env b semantic.data.next m (listPrintCode index marker registers)
      (AssemblyPrinter.putCharacter middle 41)
      (AssemblyPrinter.characterRequests browserPrintContext marker ++ headRequests ++
        AssemblyPrinter.characterRequests browserPrintContext 41) (headCost+1) := by
  refine ⟨by omega,?_⟩
  intro fuel steps s caller w state instEq enough noMutations outRoom eventRoom
  simp only [List.length_append,print_character_41_length] at outRoom eventRoom
  obtain ⟨headActs,s',w',headRun,finalState,effects,frame⟩ := print_head_phase env b semantic names m memory index head
    (.atom 0) marker registers middle headRequests headCost 1 fuel steps s caller w found headSim
    state instEq enough noMutations (by omega) (by omega)
  let ready := listPrintAfterHead env index marker registers middle head (.atom 0)
  have nilTail : ready.locs[4]? = some (.int32 (BitVec.ofNat 32 0)) := by
    simpa only [runtimeWord,SlispCompiler.pointerWord] using list_print_saved_tail env index marker registers middle head (.atom 0)
  have outTail : w'.output.length+1 ≤ 262144 := by
    rw [effects.output_length,List.length_append]
    omega
  have eventTail : w'.events.length+1 ≤ 524288 := by
    rw [effects.events_length,List.length_append]
    omega
  obtain ⟨tailActs,tailRun⟩ := list_nil_suffix env.toPutRuntime b s' caller ready w' middle rfl finalState.funcs
    nilTail (list_print_saved_middle env index marker registers middle head (.atom 0))
    (effects.mutations.trans noMutations) outTail eventTail
  have tailEffects := (PrintEffects.hit w' 35).trans (PrintEffects.character (hitWorld w' 35) 41)
  have allEffects := effects.trans tailEffects
  refine ⟨headActs ++ tailActs,s',characterWorld (hitWorld w' 35) (extendedByte 41),?_,finalState,?_,frame⟩
  · exact browser_run_trans headRun tailRun
  · simpa only [List.nil_append] using allEffects

/-- General recursive cell-tail case; both children are supplied by the source induction. -/
theorem print_cons_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index tailIndex : Nat) (head : Ptr) (marker : X86.Byte) (registers middle out : AssemblyPrinter.PrintRegisters)
    (headRequests tailRequests : List X86.TeletypeRequest) (headCost tailCost : Nat)
    (found : semantic.data.heap index = some (head,.cell tailIndex)) (tailAllocated : tailIndex < semantic.data.next)
    (headSim : PrintSimulation env b semantic.data.next m (objectPrintCode head
      (AssemblyPrinter.putCharacter registers marker)) middle headRequests headCost)
    (tailSim : PrintSimulation env b semantic.data.next m (listPrintCode tailIndex 32 middle) out tailRequests tailCost) :
    PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out
      (AssemblyPrinter.characterRequests browserPrintContext marker ++ headRequests ++ tailRequests) (headCost+tailCost+1) := by
  refine ⟨by omega,?_⟩
  intro fuel steps s caller w state instEq enough noMutations outRoom eventRoom
  simp only [List.length_append] at outRoom eventRoom
  obtain ⟨headActs,s1,w1,headRun,state1,headEffects,headFrame⟩ := print_head_phase env b semantic names m memory index head
    (.cell tailIndex) marker registers middle headRequests headCost tailRequests.length fuel steps s caller w found headSim
    state instEq (by omega) noMutations (by omega) (by omega)
  let ready := listPrintAfterHead env index marker registers middle head (.cell tailIndex)
  have outTail : (hitWorld w1 36).output.length+tailRequests.length ≤ 262144 := by
    change w1.output.length+tailRequests.length ≤ _
    rw [headEffects.output_length,List.length_append]
    omega
  have eventTail : (hitWorld w1 36).events.length+tailRequests.length ≤ 524288 := by
    change w1.events.length+tailRequests.length ≤ _
    rw [headEffects.events_length,List.length_append]
    omega
  obtain ⟨childActs,s',w',child,finalState,tailEffects,tailFrame⟩ := tailSim.2 (fuel-(headCost+1))
    (steps+BitVec.ofNat 32 (headCost+1)) s1 ready (hitWorld w1 36) state1 rfl (by omega)
    (headEffects.mutations.trans noMutations) outTail eventTail
  have child' : BrowserRun b childActs
      ⟨s1,ready,[const32 (runtimeWord (.cell tailIndex)),const32 32,const32 (registerWord middle),.basic (.call 35)],hitWorld w1 36⟩
      ⟨s',ready,[const32 (registerWord out)],w'⟩ := by
    simpa only [listPrintCode,extendedByte,BitVec.ofNat_eq_ofNat,BitVec.toNat_ofNat,Nat.reduceMod] using child
  obtain ⟨tailActs,tailRun⟩ := list_cons_suffix env.toOutputRuntime b s1 s' caller ready (runtimeWord (.cell tailIndex))
    middle out w1 w' childActs rfl state1.funcs (list_print_saved_tail env index marker registers middle head (.cell tailIndex))
    (copy_cell_tag tailIndex (memory.encoded tailIndex tailAllocated))
    (list_print_saved_middle env index marker registers middle head (.cell tailIndex)) child'
  have fuelEq : fuel-(headCost+1)-tailCost = fuel-(headCost+tailCost+1) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (headCost+1)+BitVec.ofNat 32 tailCost =
      steps+BitVec.ofNat 32 (headCost+tailCost+1) := by
    rw [print_steps_compose,show headCost+1+tailCost = headCost+tailCost+1 by omega]
  rw [fuelEq,stepsEq] at finalState
  have allEffects := headEffects.trans ((PrintEffects.hit w1 36).trans tailEffects)
  refine ⟨headActs ++ tailActs,s',w',browser_run_trans headRun tailRun,finalState,?_,headFrame.trans tailFrame⟩
  simpa only [List.nil_append] using allEffects

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_proper_simulation
#print axioms SectorLisp.WasmBridge.print_cons_simulation
