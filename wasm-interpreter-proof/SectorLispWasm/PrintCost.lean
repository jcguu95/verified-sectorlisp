import SectorLispWasm.PrintCorrect

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/- Source-only tick certificates for the actual PRINT34/35 paths. Atom names
cost one object entry and one name tick per byte plus its NUL terminator.
Character output/put32 consumes no tick. No machine state or run is a premise. -/
mutual
  inductive PrintObjectCost (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : X86.SymbolNames) :
      Ptr → AssemblyPrinter.PrintRegisters → AssemblyPrinter.PrintRegisters → List X86.TeletypeRequest → Nat → Prop where
    | atom {offset name registers} : names offset=some name → (∀ byte∈name,byte≠0) →
        PrintObjectCost context semantic names (.atom offset) registers
          (AssemblyPrinter.nameRegisters name registers) (AssemblyPrinter.nameRequests context name) (name.length+2)
    | cons {address registers out requests cost} :
        PrintListCost context semantic names address 40 registers out requests cost →
        PrintObjectCost context semantic names (.cell address) registers out requests (cost+1)

  inductive PrintListCost (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : X86.SymbolNames) :
      Nat → X86.Byte → AssemblyPrinter.PrintRegisters → AssemblyPrinter.PrintRegisters → List X86.TeletypeRequest → Nat → Prop where
    | proper {address head marker registers middle headRequests headCost} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom 0) →
        PrintObjectCost context semantic names head (AssemblyPrinter.putCharacter registers marker) middle headRequests headCost →
        PrintListCost context semantic names address marker registers (AssemblyPrinter.putCharacter middle 41)
          (AssemblyPrinter.characterRequests context marker++headRequests++AssemblyPrinter.characterRequests context 41) (headCost+1)
    | cons {address head tailAddress marker registers middle out headRequests tailRequests headCost tailCost} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.cell tailAddress) →
        PrintObjectCost context semantic names head (AssemblyPrinter.putCharacter registers marker) middle headRequests headCost →
        PrintListCost context semantic names tailAddress 32 middle out tailRequests tailCost →
        PrintListCost context semantic names address marker registers out
          (AssemblyPrinter.characterRequests context marker++headRequests++tailRequests) (headCost+tailCost+1)
    | dotted {address head tailOffset marker registers middle tailOut headRequests tailRequests headCost tailCost} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom tailOffset) → tailOffset≠0 →
        PrintObjectCost context semantic names head (AssemblyPrinter.putCharacter registers marker) middle headRequests headCost →
        PrintObjectCost context semantic names (.atom tailOffset) (AssemblyPrinter.putCharacter middle 249) tailOut tailRequests tailCost →
        PrintListCost context semantic names address marker registers (AssemblyPrinter.putCharacter tailOut 41)
          (AssemblyPrinter.characterRequests context marker++headRequests++AssemblyPrinter.characterRequests context 249++
            tailRequests++AssemblyPrinter.characterRequests context 41) (headCost+tailCost+1)
end

/-- Initial CR is a put32 call and adds no tick to the object34 certificate. -/
inductive PrintArgumentsCost (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) :
    Ptr → Ptr → AssemblyPrinter.PrintRegisters → AssemblyPrinter.PrintRegisters → List X86.TeletypeRequest → Nat → Prop where
  | empty {first registers out requests cost} :
      PrintObjectCost context semantic names first (AssemblyPrinter.putCharacter registers 13) out requests cost →
      PrintArgumentsCost context semantic names (.atom 0) first registers out
        (AssemblyPrinter.characterRequests context 13++requests) cost
  | nonempty {arguments first registers out requests cost} : arguments≠.atom 0 →
      PrintObjectCost context semantic names first registers out requests cost →
      PrintArgumentsCost context semantic names arguments first registers out requests cost

/-- Only the original finite primitive specification occurs; this certificate counts
PRINT's child ticks, excluding Apply19's own entry tick. -/
def PrintBuiltinCost (context : AssemblyPrinter.PrintContext) (names : X86.SymbolNames)
    (semantic : AssemblyLisp.EvalState) (arguments first environment : Ptr)
    (out : AssemblyLisp.EvalState) (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∃ registers requests,
    PrintArgumentsCost context semantic names arguments first ⟨28,X86.encodePtr environment⟩ registers requests cost ∧
    registers.ax=X86.encodePtr result ∧ X86.PtrInHeap semantic.data.next result ∧
    out=AssemblyPrinter.printedState semantic requests ∧ events=requests.map X86.BiosEvent.teletype

/-- Every original finite PrintObject derivation has an independent finite tick certificate. -/
theorem print_object_cost_exists (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {p : Ptr} {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest}
    (source : AssemblyPrinter.PrintObject context semantic names p registers out requests) :
    ∃ cost, PrintObjectCost context semantic names p registers out requests cost := by
  refine AssemblyPrinter.PrintObject.rec
    (motive_1:=fun p registers out requests _=>∃cost,PrintObjectCost context semantic names p registers out requests cost)
    (motive_2:=fun index marker registers out requests _=>∃cost,PrintListCost context semantic names index marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro offset name registers lookup nonzero
    exact ⟨name.length+2,.atom lookup nonzero⟩
  · intro index registers out requests child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨cost+1,.cons budget⟩
  · intro index head marker registers middle headRequests found child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨cost+1,.proper found budget⟩
  · intro index head tailIndex marker registers middle out headRequests tailRequests found headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨headCost+tailCost+1,.cons found headBudget tailBudget⟩
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨headCost+tailCost+1,.dotted found nonzero headBudget tailBudget⟩

/-- Every original finite PrintList derivation has an independent finite tick certificate. -/
theorem print_list_cost_exists (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {index : Nat} {marker : X86.Byte} {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest}
    (source : AssemblyPrinter.PrintList context semantic names index marker registers out requests) :
    ∃ cost, PrintListCost context semantic names index marker registers out requests cost := by
  refine AssemblyPrinter.PrintList.rec
    (motive_1:=fun p registers out requests _=>∃cost,PrintObjectCost context semantic names p registers out requests cost)
    (motive_2:=fun index marker registers out requests _=>∃cost,PrintListCost context semantic names index marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro offset name registers lookup nonzero
    exact ⟨name.length+2,.atom lookup nonzero⟩
  · intro index registers out requests child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨cost+1,.cons budget⟩
  · intro index head marker registers middle headRequests found child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨cost+1,.proper found budget⟩
  · intro index head tailIndex marker registers middle out headRequests tailRequests found headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨headCost+tailCost+1,.cons found headBudget tailBudget⟩
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨headCost+tailCost+1,.dotted found nonzero headBudget tailBudget⟩

theorem print_object_cost_erases (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {p : Ptr} {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (budget : PrintObjectCost context semantic names p registers out requests cost) :
    AssemblyPrinter.PrintObject context semantic names p registers out requests := by
  refine PrintObjectCost.rec
    (motive_1:=fun p registers out requests cost _=>AssemblyPrinter.PrintObject context semantic names p registers out requests)
    (motive_2:=fun index marker registers out requests cost _=>AssemblyPrinter.PrintList context semantic names index marker registers out requests)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro offset name registers lookup nonzero; exact .atom lookup nonzero
  · intro index registers out requests cost child ih; exact .cons ih
  · intro index head marker registers middle headRequests headCost found child ih; exact .proper found ih
  · intro index head tailIndex marker registers middle out headRequests tailRequests headCost tailCost found headSource tailSource ihHead ihTail
    exact .cons found ihHead ihTail
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests headCost tailCost found nonzero headSource tailSource ihHead ihTail
    exact .dotted found nonzero ihHead ihTail

theorem print_list_cost_erases (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {index : Nat} {marker : X86.Byte} {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (budget : PrintListCost context semantic names index marker registers out requests cost) :
    AssemblyPrinter.PrintList context semantic names index marker registers out requests := by
  refine PrintListCost.rec
    (motive_1:=fun p registers out requests cost _=>AssemblyPrinter.PrintObject context semantic names p registers out requests)
    (motive_2:=fun index marker registers out requests cost _=>AssemblyPrinter.PrintList context semantic names index marker registers out requests)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro offset name registers lookup nonzero; exact .atom lookup nonzero
  · intro index registers out requests cost child ih; exact .cons ih
  · intro index head marker registers middle headRequests headCost found child ih; exact .proper found ih
  · intro index head tailIndex marker registers middle out headRequests tailRequests headCost tailCost found headSource tailSource ihHead ihTail
    exact .cons found ihHead ihTail
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests headCost tailCost found nonzero headSource tailSource ihHead ihTail
    exact .dotted found nonzero ihHead ihTail

theorem print_arguments_cost_exists (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest}
    (source : AssemblyPrinter.PrintArguments context semantic names arguments first registers out requests) :
    ∃ cost, PrintArgumentsCost context semantic names arguments first registers out requests cost := by
  cases source with
  | empty child =>
    obtain ⟨cost,budget⟩:=print_object_cost_exists context semantic names child
    exact ⟨cost,.empty budget⟩
  | nonempty different child =>
    obtain ⟨cost,budget⟩:=print_object_cost_exists context semantic names child
    exact ⟨cost,.nonempty different budget⟩

theorem print_arguments_cost_erases (context : AssemblyPrinter.PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (budget : PrintArgumentsCost context semantic names arguments first registers out requests cost) :
    AssemblyPrinter.PrintArguments context semantic names arguments first registers out requests := by
  cases budget with
  | empty child => exact .empty (print_object_cost_erases context semantic names child)
  | nonempty different child => exact .nonempty different (print_object_cost_erases context semantic names child)

theorem print_builtin_cost_exists (context : AssemblyPrinter.PrintContext) (names : X86.SymbolNames)
    {semantic out : AssemblyLisp.EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyPrinter.PrintBuiltin context names semantic arguments first environment out result events) :
    ∃ cost, PrintBuiltinCost context names semantic arguments first environment out result events cost := by
  obtain ⟨registers,requests,child,resultEq,bound,outEq,eventEq⟩:=source
  obtain ⟨cost,budget⟩:=print_arguments_cost_exists context semantic names child
  exact ⟨cost,registers,requests,budget,resultEq,bound,outEq,eventEq⟩

theorem print_builtin_cost_erases (context : AssemblyPrinter.PrintContext) (names : X86.SymbolNames)
    {semantic out : AssemblyLisp.EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : PrintBuiltinCost context names semantic arguments first environment out result events cost) :
    AssemblyPrinter.PrintBuiltin context names semantic arguments first environment out result events := by
  obtain ⟨registers,requests,child,resultEq,bound,outEq,eventEq⟩:=budget
  exact ⟨registers,requests,print_arguments_cost_erases context semantic names child,resultEq,bound,outEq,eventEq⟩

/-- Every finite original PrintObject derivation has a uniform actual native object34 execution. -/
theorem print_object_cost_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (p : Ptr) (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest)
    {cost : Nat} (source : PrintObjectCost browserPrintContext semantic names p registers out requests cost) :
    PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost := by
  refine PrintObjectCost.rec
    (motive_1 := fun p registers out requests cost _ =>
      PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost)
    (motive_2 := fun index marker registers out requests cost _ =>
      PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost)
    ?_ ?_ ?_ ?_ ?_ source

  · intro offset name registers lookup nonzero
    exact print_atom_simulation env b semantic names m memory offset registers name lookup nonzero
  · intro index registers out requests cost child ih
    exact print_object_cell_simulation env b semantic names m memory index registers out requests cost
      (memory.list_allocated (print_list_cost_erases browserPrintContext semantic names child)) ih
  · intro index head marker registers middle headRequests headCost found headSource ih
    exact print_proper_simulation env b semantic names m memory index head marker registers middle
      headRequests headCost found ih
  · intro index head tailIndex marker registers middle out headRequests tailRequests headCost tailCost found headSource tailSource ihHead ihTail
    exact print_cons_simulation env b semantic names m memory index tailIndex head marker registers middle out
      headRequests tailRequests headCost tailCost found (memory.list_allocated (print_list_cost_erases browserPrintContext semantic names tailSource)) ihHead ihTail
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests headCost tailCost found nonzero headSource tailSource ihHead ihTail
    exact print_dotted_simulation env b semantic names m memory index tailOffset head marker registers middle tailOut
      headRequests tailRequests headCost tailCost found (memory.atom_bound (print_object_cost_erases browserPrintContext semantic names tailSource)) nonzero ihHead ihTail


/-- Every finite original PrintList derivation has a uniform actual native list35 execution. -/
theorem print_list_cost_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index : Nat) (marker : X86.Byte) (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest)
    {cost : Nat} (source : PrintListCost browserPrintContext semantic names index marker registers out requests cost) :
    PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost := by
  refine PrintListCost.rec
    (motive_1 := fun p registers out requests cost _ =>
      PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost)
    (motive_2 := fun index marker registers out requests cost _ =>
      PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost)
    ?_ ?_ ?_ ?_ ?_ source

  · intro offset name registers lookup nonzero
    exact print_atom_simulation env b semantic names m memory offset registers name lookup nonzero
  · intro index registers out requests cost child ih
    exact print_object_cell_simulation env b semantic names m memory index registers out requests cost
      (memory.list_allocated (print_list_cost_erases browserPrintContext semantic names child)) ih
  · intro index head marker registers middle headRequests headCost found headSource ih
    exact print_proper_simulation env b semantic names m memory index head marker registers middle
      headRequests headCost found ih
  · intro index head tailIndex marker registers middle out headRequests tailRequests headCost tailCost found headSource tailSource ihHead ihTail
    exact print_cons_simulation env b semantic names m memory index tailIndex head marker registers middle out
      headRequests tailRequests headCost tailCost found (memory.list_allocated (print_list_cost_erases browserPrintContext semantic names tailSource)) ihHead ihTail
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests headCost tailCost found nonzero headSource tailSource ihHead ihTail
    exact print_dotted_simulation env b semantic names m memory index tailOffset head marker registers middle tailOut
      headRequests tailRequests headCost tailCost found (memory.atom_bound (print_object_cost_erases browserPrintContext semantic names tailSource)) nonzero ihHead ihTail


/-- The argument-marker fragment of Apply19: empty arguments emit CR through actual
put32 before object34. The Apply dispatch and final decode remain separate duties. -/
def argumentsPrintCode (arguments first : Ptr) (registers : AssemblyPrinter.PrintRegisters) :
    List AdministrativeInstruction :=
  if arguments=.atom 0 then
    [const32 (runtimeWord first),const32 (registerWord registers),const32 (extendedByte 13),
      .basic (.call 32),.basic (.call 34)]
  else objectPrintCode first registers

/-- Complete finite original PrintArguments execution, including the real initial CR,
exact cost and ordered observations. Every object/list child comes from source induction. -/
theorem print_arguments_cost_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost browserPrintContext semantic names arguments first registers out requests cost) :
    PrintSimulation env b semantic.data.next m (argumentsPrintCode arguments first registers) out requests cost := by
  cases source with
  | nonempty different child =>
    simpa only [argumentsPrintCode,ite_eq_right different] using
      print_object_cost_simulation env b semantic names m memory first registers out requests child
  | @empty first registers out requests cost child =>
    have sim:=print_object_cost_simulation env b semantic names m memory first
      (AssemblyPrinter.putCharacter registers 13) out requests child
    refine ⟨sim.1,?_⟩
    intro fuel steps s caller w state instanceEq enough noMutations outputRoom eventRoom
    simp only [List.length_append] at outputRoom eventRoom
    obtain ⟨putActions,put⟩:=put_correct env.toPutRuntime b s caller w (registerWord registers) (extendedByte 13)
      instanceEq state.funcs noMutations
      (by rw [character_request_bytes,List.length_map]; omega)
      (by rw [character_request_bytes,List.length_map]; omega)
    rw [put_registers_refine] at put
    have before:=PrintEffects.character w 13
    have childOutput : (characterWorld w (extendedByte 13)).output.length+requests.length≤262144 := by
      rw [before.output_length]; omega
    have childEvents : (characterWorld w (extendedByte 13)).events.length+requests.length≤524288 := by
      rw [before.events_length]; omega
    obtain ⟨childActions,s',w',run,final,effects,frame⟩:=sim.2 fuel steps s caller
      (characterWorld w (extendedByte 13)) state instanceEq enough
      (before.mutations.trans noMutations) childOutput childEvents
    have prepared:=browser_run_append (browser_run_values put [.int32 (runtimeWord first)]) [.basic (.call 34)]
    have prepared' : BrowserRun b putActions
        ⟨s,caller,argumentsPrintCode (.atom 0) first registers,w⟩
        ⟨s,caller,objectPrintCode first (AssemblyPrinter.putCharacter registers 13),characterWorld w (extendedByte 13)⟩ := by
      simpa only [argumentsPrintCode,ite_eq_left rfl,ite_true,objectPrintCode,valuesBrowserConfig,appendBrowserConfig,
        vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using prepared
    exact ⟨_,s',w',browser_run_trans prepared' run,final,before.trans effects,frame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_object_cost_exists
#print axioms SectorLisp.WasmBridge.print_list_cost_exists
#print axioms SectorLisp.WasmBridge.print_object_cost_erases
#print axioms SectorLisp.WasmBridge.print_list_cost_erases
#print axioms SectorLisp.WasmBridge.print_arguments_cost_exists
#print axioms SectorLisp.WasmBridge.print_arguments_cost_erases
#print axioms SectorLisp.WasmBridge.print_builtin_cost_exists
#print axioms SectorLisp.WasmBridge.print_builtin_cost_erases
#print axioms SectorLisp.WasmBridge.print_object_cost_simulation
#print axioms SectorLisp.WasmBridge.print_list_cost_simulation

#print axioms SectorLisp.WasmBridge.print_arguments_cost_simulation
