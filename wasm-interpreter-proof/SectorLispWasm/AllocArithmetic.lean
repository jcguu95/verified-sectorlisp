import SectorLispWasm.Arithmetic
import SectorLispWasm.AllocBody

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual local frame after set_local; the instance is retained. -/
def setLocalFrame (f : Frame) (k : Nat) (v : Wasm.Value) : Frame :=
  {f with locs := f.locs.set k v}

def allocAddressFragment : List AdministrativeInstruction :=
  toEList (AllocBody.body.drop 9 |>.take 6)

theorem alloc_address_fragment_exact : allocAddressFragment =
    [const32 65536,.basic (.getLocal 2),const32 8,.basic (.binop .i32 (.i .mul)),
     .basic (.binop .i32 (.i .add)),.basic (.setLocal 3)] := by decide +kernel

/-- Execute the address computation and original local assignment from alloc's decoded body. -/
theorem alloc_address_execution (s : StoreRecord) (f : Frame) (next : Nat)
    (lookup : f.locs[2]? = some (.int32 (BitVec.ofNat 32 next))) (locals : 3 < f.locs.length) :
    ReduceTrans (s,f,allocAddressFragment)
      (s,setLocalFrame f 3 (.int32 (BitVec.ofNat 32 (cellAddress next))),[]) := by
  let idx := BitVec.ofNat 32 next
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 3)
  have h1 : ReduceTuple (s,f,allocAddressFragment)
      (s,f,[const32 65536,const32 idx,const32 8,mul,add,put]) := by
    rw [alloc_address_fragment_exact]
    simpa only [ReduceTuple, const32, mul, add, put, idx,
      List.cons_append, List.nil_append] using
      reduce_context (Reduce.getLocal lookup) [const32 65536] [const32 8,mul,add,put] rfl
  have h2 : ReduceTuple (s,f,[const32 65536,const32 idx,const32 8,mul,add,put])
      (s,f,[const32 65536,const32 (idx*8),add,put]) := by
    simpa only [ReduceTuple, mul, List.cons_append, List.nil_append] using
      reduce_context (mul_step s f idx 8) [const32 65536] [add,put] rfl
  have h3 : ReduceTuple (s,f,[const32 65536,const32 (idx*8),add,put])
      (s,f,[const32 (BitVec.ofNat 32 (cellAddress next)),put]) := by
    simpa only [ReduceTuple, add, idx, alloc_address_word,
      List.cons_append, List.nil_append] using
      reduce_append (add_step s f 65536 (idx*8)) [put]
  have h4 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (cellAddress next)),put])
      (s,setLocalFrame f 3 (.int32 (BitVec.ofNat 32 (cellAddress next))),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

/-- The address assigned by the actual instruction is available at local 3. -/
theorem alloc_address_local (f : Frame) (next : Nat) (locals : 3 < f.locs.length) :
    (setLocalFrame f 3 (.int32 (BitVec.ofNat 32 (cellAddress next)))).locs[3]? =
      some (.int32 (BitVec.ofNat 32 (cellAddress next))) := by
  simpa only [setLocalFrame] using List.getElem?_set_self locals

/-- Argument locals survive the address assignment. -/
theorem setLocalFrame_other (f : Frame) (k j : Nat) (v : Wasm.Value) (h : k ≠ j) :
    (setLocalFrame f k v).locs[j]? = f.locs[j]? := by
  simp [setLocalFrame,h]

def allocReturnFragment : List AdministrativeInstruction := toEList (AllocBody.body.drop 29)

theorem alloc_return_fragment_exact : allocReturnFragment =
    [const32 32768,.basic (.getLocal 2),const32 4,.basic (.binop .i32 (.i .mul)),
     .basic (.binop .i32 (.i .add))] := by decide +kernel

/-- The exact return instruction suffix produces the source cell pointer. -/
theorem alloc_return_execution (s : StoreRecord) (f : Frame) (next : Nat)
    (lookup : f.locs[2]? = some (.int32 (BitVec.ofNat 32 next))) :
    ReduceTrans (s,f,allocReturnFragment) (s,f,[const32 (runtimeWord (.cell next))]) := by
  let idx := BitVec.ofNat 32 next
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  have h1 : ReduceTuple (s,f,allocReturnFragment)
      (s,f,[const32 32768,const32 idx,const32 4,mul,add]) := by
    rw [alloc_return_fragment_exact]
    simpa only [ReduceTuple, const32, mul, add, idx,
      List.cons_append, List.nil_append] using
      reduce_context (Reduce.getLocal lookup) [const32 32768] [const32 4,mul,add] rfl
  have h2 : ReduceTuple (s,f,[const32 32768,const32 idx,const32 4,mul,add])
      (s,f,[const32 32768,const32 (idx*4),add]) := by
    simpa only [ReduceTuple, mul, List.cons_append, List.nil_append] using
      reduce_context (mul_step s f idx 4) [const32 32768] [add] rfl
  have h3 : ReduceTuple (s,f,[const32 32768,const32 (idx*4),add])
      (s,f,[const32 (runtimeWord (.cell next))]) := by
    simpa only [ReduceTuple, add, idx, alloc_pointer_word] using add_step s f 32768 (idx*4)
  exact .tail (.tail (.tail .refl h1) h2) h3

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_address_fragment_exact
#print axioms SectorLisp.WasmBridge.alloc_address_execution
#print axioms SectorLisp.WasmBridge.alloc_address_local
#print axioms SectorLisp.WasmBridge.setLocalFrame_other
#print axioms SectorLisp.WasmBridge.alloc_return_fragment_exact
#print axioms SectorLisp.WasmBridge.alloc_return_execution
