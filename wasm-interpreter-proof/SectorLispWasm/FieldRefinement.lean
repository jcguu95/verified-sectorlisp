import SectorLispWasm.FieldCell

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Both complete native field calls return the fields represented by the existing source heap. -/
theorem field_cell_refines (env : FieldRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (heap : Heap) (index count : Nat) (p q : Ptr) (g : Global)
    (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count)
    (memory : s.mems[0]? = some m) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m)
    (stored : HeapStored heap count (memoryView m.data)) (found : heap index = some (p,q)) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),.basic (.call 10)])
      (s,caller,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),.basic (.call 11)])
      (s,caller,[const32 (runtimeWord q)]) := by
  obtain ⟨head,tail⟩ := heapStored_fetch stored room found
  have car := car_cell_correct env s caller m index count g instEq funcs lookup value bound countFits room
    memory fits (by omega)
  have cdr := cdr_cell_correct env s caller m index count g instEq funcs lookup value bound countFits room
    memory fits (by omega)
  simpa only [Nat.add_zero,head,tail] using And.intro car cdr

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.field_cell_refines
