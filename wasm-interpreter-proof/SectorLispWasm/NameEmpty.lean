import SectorLispWasm.NamePrefix

namespace SectorLisp.WasmBridge
open Wasm

/-- Complete actual native print_name NUL path, through the original early-return labels. -/
theorem name_empty_execution (env : PrintRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (fuel : Nat) (steps offset registers : I32) (state : PrintRuntimeState env fuel steps s m)
    (positive : 0 < fuel) (instanceEq : caller.inst = env.inst)
    (atom : offset.toNat < 32768) (capacity : offset.toNat+1 ≤ lengthMem m)
    (nul : memoryView m.data offset.toNat = 0) :
    ReduceTrans (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
      (printTickStore env s fuel steps,caller,[const32 (registers &&& (-256 : I32))]) := by
  let s1 := printTickStore env s fuel steps
  let entry : Frame := {inst := env.inst,locs := [.int32 offset,.int32 registers,.int32 (BitVec.ofNat 32 0)]}
  let ready := setLocalFrame entry 2 (.int32 (extendedByte (memoryView m.data offset.toNat)))
  let rest := toEList PrintBody.nameRecurse
  have savedByte : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 0)) := by
    simp [ready,entry,setLocalFrame,nul,extendedByte]
  have savedRegisters : ready.locs[1]? = some (.int32 registers) := by
    simp [ready,entry,setLocalFrame]
  have prefixRun := name_native_prefix env s caller m fuel steps offset registers state positive instanceEq atom capacity
  have selected : ReduceTrans (s1,ready,toEList PrintBody.nameCheck)
      (s1,ready,[.basic (.block (.result none) PrintBody.nameReturn)]) := by
    simpa only [PrintBody.nameCheck,ite_true] using
      local_zero_if s1 ready 2 (BitVec.ofNat 32 0) PrintBody.nameReturn [] savedByte
  have selectedWrapped := reduceTrans_native_context (reduceTrans_append selected rest) caller 1
  have prepared : ReduceTrans (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
      (s1,caller,[.local 1 ready [.label 1 []
        ([.basic (.block (.result none) PrintBody.nameReturn)] ++ rest)]]) := by
    have prefixRun' : ReduceTrans (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
        (s1,caller,[.local 1 ready [.label 1 [] (toEList PrintBody.nameCheck ++ rest)]]) := by
      simpa only [s1,ready,entry,rest,toEList,List.map_append] using prefixRun
    exact prefixRun'.trans selectedWrapped
  have enter : Reduce s1 ready [.basic (.block (.result none) PrintBody.nameReturn)]
      s1 ready [.label 0 [] (toEList PrintBody.nameReturn)] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have entered : ReduceTuple
      (s1,caller,[.local 1 ready [.label 1 []
        ([.basic (.block (.result none) PrintBody.nameReturn)] ++ rest)]])
      (s1,caller,[.local 1 ready [.label 1 []
        ([.label 0 [] (toEList PrintBody.nameReturn)] ++ rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append enter rest) 1)
  have returned := name_return_execution s1 ready registers savedRegisters
  have returnedWrapped := reduceTrans_native_context
    (reduceTrans_append (reduceTrans_label_context returned 0) rest) caller 1
  have throughBody := (prepared.tail entered).trans returnedWrapped
  exact throughBody.tail (name_native_early_return s1 caller ready registers rest)

/-- The complete native NUL path realizes original nameRegisters [], consuming one actual tick. -/
theorem name_empty_refines (env : PrintRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (fuel : Nat) (steps offset : I32) (registers : AssemblyPrinter.PrintRegisters)
    (state : PrintRuntimeState env fuel steps s m) (positive : 0 < fuel)
    (instanceEq : caller.inst = env.inst) (atom : offset.toNat < 32768)
    (capacity : offset.toNat+1 ≤ lengthMem m) (nul : memoryView m.data offset.toNat = 0) :
    ReduceTrans (s,caller,[const32 offset,const32 (registerWord registers),.basic (.call 33)])
      (printTickStore env s fuel steps,caller,
        [const32 (registerWord (AssemblyPrinter.nameRegisters [] registers))]) ∧
    PrintRuntimeState env (fuel-1) (steps+1) (printTickStore env s fuel steps) m := by
  have run := name_empty_execution env s caller m fuel steps offset (registerWord registers)
    state positive instanceEq atom capacity nul
  rw [name_registers_clear] at run
  exact ⟨run,state.afterTick positive⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_empty_execution
#print axioms SectorLisp.WasmBridge.name_empty_refines
