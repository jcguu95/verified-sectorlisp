import SectorLispWasm.RepairedPairedPrintTransport

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Exact source register operations, including the silent terminating NUL.
This is not a target execution or an observation-only surrogate. -/
inductive PrintRegisterOp where
  | character (byte : X86.Byte)
  | clearLow

def applyPrintRegisterOp (op : PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters) : AssemblyPrinter.PrintRegisters :=
  match op with
  | .character byte => AssemblyPrinter.putCharacter registers byte
  | .clearLow => {registers with ax:=AssemblyPrinter.replaceLow registers.ax 0}

def runPrintRegisterOps : List PrintRegisterOp → AssemblyPrinter.PrintRegisters → AssemblyPrinter.PrintRegisters
  | [],registers => registers
  | op::rest,registers => runPrintRegisterOps rest (applyPrintRegisterOp op registers)

def namePrintRegisterOps (name : List X86.Byte) : List PrintRegisterOp :=
  name.map PrintRegisterOp.character++[.clearLow]

private theorem run_ops_append (left right : List PrintRegisterOp) (registers : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (left++right) registers=runPrintRegisterOps right (runPrintRegisterOps left registers) := by
  induction left generalizing registers with
  | nil => rfl
  | cons op rest ih => simpa only [List.cons_append,runPrintRegisterOps] using ih (applyPrintRegisterOp op registers)

private theorem run_name_ops (name : List X86.Byte) (registers : AssemblyPrinter.PrintRegisters) :
    runPrintRegisterOps (namePrintRegisterOps name) registers=AssemblyPrinter.nameRegisters name registers := by
  induction name generalizing registers with
  | nil => rfl
  | cons byte rest ih =>
    simpa only [namePrintRegisterOps,List.map_cons,List.cons_append,runPrintRegisterOps,applyPrintRegisterOp,
      AssemblyPrinter.nameRegisters] using ih (AssemblyPrinter.putCharacter registers byte)

macro "paired_print_trace_branches" paired:term : tactic => `(tactic| (
  next =>
    intro offset name registers found nonzero
    refine ⟨namePrintRegisterOps name,(run_name_ops name registers).symm,?_⟩
    intro initial
    rw [run_name_ops]
    exact .atom found nonzero
  next =>
    intro address registers out requests cost child ih
    obtain ⟨ops,same,all⟩:=ih
    exact ⟨ops,same,fun initial=>.cons (all initial)⟩
  next =>
    intro address head marker registers middle requests cost found child ih
    obtain ⟨ops,same,all⟩:=ih
    refine ⟨[.character marker]++ops++[.character 41],?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←same]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.proper ((($paired).fields address head (.atom 0)).mp found)
          (all (AssemblyPrinter.putCharacter initial marker)))
  next =>
    intro address head tail marker registers middle out headRequests tailRequests headCost tailCost
      found headSource tailSource ihHead ihTail
    obtain ⟨headOps,headSame,headAll⟩:=ihHead
    obtain ⟨tailOps,tailSame,tailAll⟩:=ihTail
    refine ⟨[.character marker]++headOps++tailOps,?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←headSame,←tailSame]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.cons ((($paired).fields address head (.cell tail)).mp found)
          (headAll (AssemblyPrinter.putCharacter initial marker))
          (tailAll (runPrintRegisterOps headOps (AssemblyPrinter.putCharacter initial marker))))
  next =>
    intro address head tail marker registers middle tailOut headRequests tailRequests headCost tailCost
      found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headOps,headSame,headAll⟩:=ihHead
    obtain ⟨tailOps,tailSame,tailAll⟩:=ihTail
    refine ⟨[.character marker]++headOps++[.character 249]++tailOps++[.character 41],?_,?_⟩
    · simp only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append,←headSame,←tailSame]
    · intro initial
      simpa only [run_ops_append,runPrintRegisterOps,applyPrintRegisterOp,List.nil_append] using
        (PrintListCost.dotted ((($paired).fields address head (.atom tail)).mp found) nonzero
          (headAll (AssemblyPrinter.putCharacter initial marker))
          (tailAll (AssemblyPrinter.putCharacter
            (runPrintRegisterOps headOps (AssemblyPrinter.putCharacter initial marker)) 249)))
))

/-- All original finite object/name/list rules construct their exact register
operation trace and the mapped source for ANY incoming AX/DX. No DX agreement,
target source, machine run or returned alias identity is assumed. -/
theorem paired_print_object_register_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context left names pointer registers out requests cost) :
    ∃ ops, out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintObjectCost context right names (mapPtr sigma pointer) initial (runPrintRegisterOps ops initial) requests cost := by
  refine PrintObjectCost.rec
    (motive_1:=fun pointer registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintObjectCost context right names (mapPtr sigma pointer) initial (runPrintRegisterOps ops initial) requests cost)
    (motive_2:=fun address marker registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintListCost context right names (sigma address) marker initial (runPrintRegisterOps ops initial) requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  paired_print_trace_branches paired

/-- Proper, cell-tail and dotted lists construct a register trace usable under
arbitrary mapped DX, preserving original requests and exact source tick cost. -/
theorem paired_print_list_register_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {address : Nat} {marker : X86.Byte}
    {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintListCost context left names address marker registers out requests cost) :
    ∃ ops, out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintListCost context right names (sigma address) marker initial (runPrintRegisterOps ops initial) requests cost := by
  refine PrintListCost.rec
    (motive_1:=fun pointer registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintObjectCost context right names (mapPtr sigma pointer) initial (runPrintRegisterOps ops initial) requests cost)
    (motive_2:=fun address marker registers out requests cost _=>∃ ops,out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintListCost context right names (sigma address) marker initial (runPrintRegisterOps ops initial) requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  paired_print_trace_branches paired

/-- The original argument marker constructs the silent/character trace before
its object source. ANY incoming raw register pair is accepted by the mapping. -/
theorem paired_print_arguments_register_trace {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context left names arguments first registers out requests cost) :
    ∃ ops, out=runPrintRegisterOps ops registers ∧ ∀ initial,
      PrintArgumentsCost context right names (mapPtr sigma arguments) (mapPtr sigma first) initial
        (runPrintRegisterOps ops initial) requests cost := by
  cases source with
  | empty child =>
    obtain ⟨ops,same,all⟩:=paired_print_object_register_trace paired child
    refine ⟨.character 13::ops,?_,?_⟩
    · simpa only [runPrintRegisterOps,applyPrintRegisterOp] using same
    · intro initial
      exact .empty (all (AssemblyPrinter.putCharacter initial 13))
  | nonempty different child =>
    obtain ⟨ops,same,all⟩:=paired_print_object_register_trace paired child
    have mapped : mapPtr sigma arguments≠.atom 0 := by
      cases arguments with
      | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
      | cell address => intro impossible;cases impossible
    exact ⟨ops,same,fun initial=>.nonempty mapped (all initial)⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_register_trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_register_trace
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_arguments_register_trace
