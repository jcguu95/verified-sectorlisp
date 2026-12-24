import SectorLispWasm.NameModel

namespace SectorLisp.WasmBridge
open Wasm

/-- Original offset+1 and register/byte reads prepare both real native calls in source order. -/
theorem name_recurse_arguments (s : StoreRecord) (f : Frame) (offset registers byte : I32)
    (savedOffset : f.locs[0]? = some (.int32 offset))
    (savedRegisters : f.locs[1]? = some (.int32 registers))
    (savedByte : f.locs[2]? = some (.int32 byte)) :
    ReduceTrans (s,f,toEList PrintBody.nameRecurse)
      (s,f,[const32 (offset+1),const32 registers,const32 byte,.basic (.call 32),.basic (.call 33)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let rest : List AdministrativeInstruction :=
    [.basic (.getLocal 1),.basic (.getLocal 2),.basic (.call 32),.basic (.call 33)]
  have readOffset : ReduceTuple (s,f,toEList PrintBody.nameRecurse)
      (s,f,[const32 offset,const32 1,add] ++ rest) := by
    exact reduce_append (Reduce.getLocal savedOffset) ([const32 1,add] ++ rest)
  have increment : ReduceTuple (s,f,[const32 offset,const32 1,add] ++ rest)
      (s,f,[const32 (offset+1)] ++ rest) := reduce_append (add_step s f offset 1) rest
  have readRegisters : ReduceTuple (s,f,[const32 (offset+1)] ++ rest)
      (s,f,[const32 (offset+1),const32 registers,.basic (.getLocal 2),.basic (.call 32),.basic (.call 33)]) := by
    exact reduce_context (Reduce.getLocal savedRegisters) [const32 (offset+1)]
      [.basic (.getLocal 2),.basic (.call 32),.basic (.call 33)] rfl
  have readByte : ReduceTuple
      (s,f,[const32 (offset+1),const32 registers,.basic (.getLocal 2),.basic (.call 32),.basic (.call 33)])
      (s,f,[const32 (offset+1),const32 registers,const32 byte,.basic (.call 32),.basic (.call 33)]) := by
    exact reduce_context (Reduce.getLocal savedByte) [const32 (offset+1),const32 registers]
      [.basic (.call 32),.basic (.call 33)] rfl
  exact .tail (.tail (.tail (.tail .refl readOffset) increment) readRegisters) readByte

/-- The actual non-NUL branch reaches the recursive arguments, without any child execution premise. -/
theorem name_nonzero_arguments (s : StoreRecord) (f : Frame) (offset registers byte : I32)
    (savedOffset : f.locs[0]? = some (.int32 offset))
    (savedRegisters : f.locs[1]? = some (.int32 registers))
    (savedByte : f.locs[2]? = some (.int32 byte)) (nonzero : byte ≠ BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))
      (s,f,[const32 (offset+1),const32 registers,const32 byte,.basic (.call 32),.basic (.call 33)]) := by
  have checked := reduceTrans_append (name_nonzero_check s f byte savedByte nonzero) (toEList PrintBody.nameRecurse)
  have checked' : ReduceTrans (s,f,toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))
      (s,f,toEList PrintBody.nameRecurse) := by
    simpa only [toEList,List.map_append,List.nil_append] using checked
  exact checked'.trans (name_recurse_arguments s f offset registers byte savedOffset savedRegisters savedByte)

theorem name_steps_add (steps : I32) (n : Nat) :
    steps+1+BitVec.ofNat 32 n = steps+BitVec.ofNat 32 (n+1) := by
  change (steps+BitVec.ofNat 32 1)+BitVec.ofNat 32 n = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm 1 n]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_recurse_arguments
#print axioms SectorLisp.WasmBridge.name_nonzero_arguments
#print axioms SectorLisp.WasmBridge.name_steps_add
