import SectorLispWasm.ByteMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- Unsigned atomic-field value from the original two little-endian bytes. -/
def halfWord (lo hi : X86.Byte) : I32 := BitVec.ofNat 32 (lo.toNat+256*hi.toNat)
def halfAt (m : Memory) (a : Nat) : I32 := halfWord (memoryView m.data a) (memoryView m.data (a+1))

/-- Finite memory constructs the two actual bytes. -/
theorem load_half_bytes (m : Memory) (a off : Nat) (bound : a+off+2 ≤ lengthMem m) :
    load m a off 2 = some [memoryView m.data (a+off),memoryView m.data (a+off+1)] := by
  unfold load
  rw [ite_eq_left (by omega)]
  change those [m.data.memLookup (a+off),m.data.memLookup (a+off+1)] = _
  rw [lookup_view _ _ (by unfold lengthMem at bound; omega),
    lookup_view _ _ (by unfold lengthMem at bound; omega)]
  rfl

theorem load_half_packed (m : Memory) (a off : Nat) (bound : a+off+2 ≤ lengthMem m) :
    loadPacked .u m a off 2 4 = some [memoryView m.data (a+off),memoryView m.data (a+off+1),0,0] := by
  rw [loadPacked,load_half_bytes m a off bound]
  simp [signExtend,bytesTakefill]

theorem deserialize_half (lo hi : X86.Byte) :
    wasmDeserialise [lo,hi,0,0] .i32 = .int32 (halfWord lo hi) := by
  rw [deserialize_four]
  rfl

/-- The real load16_u with offsets0/2, including unsigned extension. -/
theorem load_half_step (s : StoreRecord) (f : Frame) (m : Memory) (a : I32) (off : Nat)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (bound : a.toNat+off+2 ≤ lengthMem m) :
    Reduce s f [const32 a,.basic (.load .i32 (some (.i16,.u)) ⟨0,1,off⟩)]
      s f [const32 (halfAt m (a.toNat+off))] := by
  have step := Reduce.loadPackedSuccess (s := s) (f := f) (t := .i32) (tp := .i16)
    (k := .i32 a) (ma := ⟨0,1,off⟩) (sx := .u) 0 m rfl binding memory
    (load_half_packed m a.toNat off bound)
  simpa only [const32,AddressOperand.value,deserialize_half,halfAt] using step

/-- Original local load fragment; no load-result or runtime-correctness premise. -/
theorem local_half_load (s : StoreRecord) (f : Frame) (m : Memory) (a : I32) (off j : Nat)
    (saved : f.locs[j]? = some (.int32 a)) (binding : f.inst.memory[0]? = some 0)
    (memory : s.mems[0]? = some m) (bound : a.toNat+off+2 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList [.getLocal j,.load .i32 (some (.i16,.u)) ⟨0,1,off⟩])
      (s,f,[const32 (halfAt m (a.toNat+off))]) := by
  have read : ReduceTuple (s,f,toEList [.getLocal j,.load .i32 (some (.i16,.u)) ⟨0,1,off⟩])
      (s,f,[const32 a,.basic (.load .i32 (some (.i16,.u)) ⟨0,1,off⟩)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.load .i32 (some (.i16,.u)) ⟨0,1,off⟩)]
  exact .tail (.tail .refl read) (load_half_step s f m a off binding memory bound)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.load_half_bytes
#print axioms SectorLisp.WasmBridge.load_half_packed
#print axioms SectorLisp.WasmBridge.deserialize_half
#print axioms SectorLisp.WasmBridge.load_half_step
#print axioms SectorLisp.WasmBridge.local_half_load
