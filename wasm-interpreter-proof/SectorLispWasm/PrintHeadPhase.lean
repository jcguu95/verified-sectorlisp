import SectorLispWasm.PrintSimulation

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def listPrintEntry (env : ListRuntime) (index : Nat) (marker : X86.Byte)
    (registers : AssemblyPrinter.PrintRegisters) : Frame :=
  {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (extendedByte marker),
    .int32 (registerWord registers),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0)]}

def listPrintAfterHead (env : ListRuntime) (index : Nat) (marker : X86.Byte)
    (registers middle : AssemblyPrinter.PrintRegisters) (head tail : Ptr) : Frame :=
  setLocalFrame (listFields (listPrintEntry env index marker registers) head tail) 5 (.int32 (registerWord middle))

def listPrintSuffix : List AdministrativeInstruction := toEList (listConsCheck ++ listNilCheck ++ listDotted)

theorem list_print_saved_tail (env : ListRuntime) (index : Nat) (marker : X86.Byte)
    (registers middle : AssemblyPrinter.PrintRegisters) (head tail : Ptr) :
    (listPrintAfterHead env index marker registers middle head tail).locs[4]? = some (.int32 (runtimeWord tail)) := by
  simp [listPrintAfterHead,listFields,listPrintEntry,setLocalFrame]

theorem list_print_saved_middle (env : ListRuntime) (index : Nat) (marker : X86.Byte)
    (registers middle : AssemblyPrinter.PrintRegisters) (head tail : Ptr) :
    (listPrintAfterHead env index marker registers middle head tail).locs[5]? = some (.int32 (registerWord middle)) := by
  simp [listPrintAfterHead,listFields,listPrintEntry,setLocalFrame]

/-- Full list35 entry through real field reads, marker output and a proved arbitrary head.
The remaining reserve bounds later tail output; the supplied head simulation comes from source induction. -/
theorem print_head_phase (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index : Nat) (head tail : Ptr) (marker : X86.Byte) (registers middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost reserve fuel : Nat) (steps : I32)
    (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (found : semantic.data.heap index = some (head,tail))
    (headSim : PrintSimulation env b semantic.data.next m (objectPrintCode head
      (AssemblyPrinter.putCharacter registers marker)) middle headRequests headCost)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instEq : caller.inst = env.inst)
    (enough : headCost+1 ≤ fuel) (noMutations : w.mutations = [])
    (outRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length+reserve ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+headRequests.length+reserve ≤ 524288) :
    ∃ acts s' w', BrowserRun b acts ⟨s,caller,listPrintCode index marker registers,w⟩
      ⟨s',caller,[.local 1 (listPrintAfterHead env index marker registers middle head tail) [.label 1 [] listPrintSuffix]],w'⟩ ∧
      ListRuntimeState env semantic.data.next (fuel-(headCost+1)) (steps+BitVec.ofNat 32 (headCost+1)) s' m ∧
      PrintEffects w w' (AssemblyPrinter.characterRequests browserPrintContext marker ++ headRequests) ∧ PrintStoreFrame s s' := by
  let entry := listPrintEntry env index marker registers
  let ready := listFields entry head tail
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  let w1 := characterWorld w (extendedByte marker)
  have allocated := memory.allocated index head tail found
  have positive : 0 < fuel := by omega
  have state1 : ListRuntimeState env semantic.data.next (fuel-1) (steps+1) s1 m := state.afterTick positive
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (list_native_prefix env s caller m semantic.data.heap index semantic.data.next fuel steps
      (extendedByte marker) (registerWord registers) head tail state instEq positive memory.heap found allocated
      (memory.encoded index allocated) (memory.addressFits index allocated) (memory.cellCapacity index allocated)) b w
  have markerEffects := PrintEffects.character w marker
  have outChild : w1.output.length+headRequests.length ≤ 262144 := by
    change (characterWorld w (extendedByte marker)).output.length+headRequests.length ≤ _
    rw [markerEffects.output_length]
    omega
  have eventChild : w1.events.length+headRequests.length ≤ 524288 := by
    change (characterWorld w (extendedByte marker)).events.length+headRequests.length ≤ _
    rw [markerEffects.events_length]
    omega
  obtain ⟨childActs,s',w',child,finalState,effects,frame⟩ := headSim.2 (fuel-1) (steps+1) s1 ready w1 state1 rfl
    (by omega) noMutations outChild eventChild
  have markerLength : (characterBytes (extendedByte marker)).length =
      (AssemblyPrinter.characterRequests browserPrintContext marker).length := by
    rw [character_request_bytes,List.length_map]
  obtain ⟨headActs,headRun⟩ := list_head_composition env.toPutRuntime b s1 s' ready (runtimeWord head)
    registers middle marker w w' childActs rfl state1.funcs
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame]) noMutations
    (by rw [markerLength]; omega) (by rw [markerLength]; omega) child
  have wrapped := browser_run_native (browser_run_label (browser_run_append headRun listPrintSuffix) 1 []) caller 1
  have wrapped' : BrowserRun b headActs
      ⟨s1,caller,[.local 1 ready [.label 1 [] (toEList listAfterFields)]],w⟩
      ⟨s',caller,[.local 1 (listPrintAfterHead env index marker registers middle head tail)
        [.label 1 [] listPrintSuffix]],w'⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,list_after_fields_exact,listPrintSuffix,
      listPrintAfterHead,toEList,List.map_append,List.append_assoc,List.nil_append,ready,entry] using wrapped
  have path := browser_run_trans pre wrapped'
  have fuelEq : fuel-1-headCost = fuel-(headCost+1) := by omega
  rw [fuelEq,name_steps_add] at finalState
  exact ⟨preActs ++ headActs,s',w',path,finalState,markerEffects.trans effects,(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans frame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_print_saved_tail
#print axioms SectorLisp.WasmBridge.list_print_saved_middle
#print axioms SectorLisp.WasmBridge.print_head_phase
