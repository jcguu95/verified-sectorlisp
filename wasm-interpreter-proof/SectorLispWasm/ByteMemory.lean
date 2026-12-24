import SectorLispWasm.PutRefinement
import SectorLispWasm.WordMemory
import SectorLispWasm.AllocArithmetic

namespace SectorLisp.WasmBridge
open Wasm

/-- Finite linear memory constructs the exact single byte; no load-result hypothesis. -/
theorem load_byte_bytes (m : Memory) (a : Nat) (bound : a+1 ≤ lengthMem m) :
    load m a 0 1 = some [memoryView m.data a] := by
  unfold load
  rw [ite_eq_left (by simpa using bound)]
  change those [m.data.memLookup a] = _
  rw [lookup_view _ _ (by unfold lengthMem at bound; omega)]
  rfl

/-- Actual unsigned packed load zero-extends its byte to the four-byte i32 representation. -/
theorem load_byte_packed (m : Memory) (a : Nat) (bound : a+1 ≤ lengthMem m) :
    loadPacked .u m a 0 1 4 = some [memoryView m.data a,0,0,0] := by
  rw [loadPacked,load_byte_bytes m a bound]
  simp [signExtend,bytesTakefill]

theorem deserialize_byte (byte : X86.Byte) :
    wasmDeserialise [byte,0,0,0] .i32 = .int32 (extendedByte byte) := by
  rw [deserialize_four]
  rfl

/-- The shipped i32.load8_u reads the original finite memory and returns the exact extended byte. -/
theorem load_byte_step (s : StoreRecord) (f : Frame) (m : Memory) (a : I32)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (bound : a.toNat+1 ≤ lengthMem m) :
    Reduce s f [const32 a,.basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)]
      s f [const32 (extendedByte (memoryView m.data a.toNat))] := by
  have step := Reduce.loadPackedSuccess (s := s) (f := f) (t := .i32) (tp := .i8)
    (k := .i32 a) (ma := ⟨0,0,0⟩) (sx := .u) 0 m rfl binding memory (load_byte_packed m a.toNat bound)
  simpa only [const32,AddressOperand.value,deserialize_byte] using step

/-- Original local-read/load8_u/setLocal fragment; source lookup follows from finite memory. -/
theorem local_byte_load (s : StoreRecord) (f : Frame) (m : Memory) (a : I32) (j k : Nat)
    (saved : f.locs[j]? = some (.int32 a)) (locals : k < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (bound : a.toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList [.getLocal j,.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,.setLocal k])
      (s,setLocalFrame f k (.int32 (extendedByte (memoryView m.data a.toNat))),[]) := by
  let load : AdministrativeInstruction := .basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)
  let put : AdministrativeInstruction := .basic (.setLocal k)
  have read : ReduceTuple (s,f,toEList [.getLocal j,.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,.setLocal k])
      (s,f,[const32 a,load,put]) := by
    exact reduce_append (Reduce.getLocal saved) [load,put]
  have loaded : ReduceTuple (s,f,[const32 a,load,put])
      (s,f,[const32 (extendedByte (memoryView m.data a.toNat)),put]) := by
    simpa only [ReduceTuple,load,List.cons_append,List.nil_append] using
      reduce_append (load_byte_step s f m a binding memory bound) [put]
  have assigned : ReduceTuple (s,f,[const32 (extendedByte (memoryView m.data a.toNat)),put])
      (s,setLocalFrame f k (.int32 (extendedByte (memoryView m.data a.toNat))),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail .refl read) loaded) assigned

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.load_byte_bytes
#print axioms SectorLisp.WasmBridge.load_byte_packed
#print axioms SectorLisp.WasmBridge.deserialize_byte
#print axioms SectorLisp.WasmBridge.load_byte_step
#print axioms SectorLisp.WasmBridge.local_byte_load
