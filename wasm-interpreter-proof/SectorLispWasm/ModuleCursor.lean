import SectorLispWasm.ParserWindows
namespace SectorLisp.WasmBridge.ModuleCursor
open Wasm Wasm.Binary
/-- Cursor on a shared buffer; bounds are exactly ByteArray.toByteSlice's clamps. -/
def window (b : ByteArray) (a z : Nat) : ByteSlice := b.toByteSlice a z
/-- All three structural fields, including out-of-range cursor clamps. -/
theorem fields (b : ByteArray) (a z : Nat) :
    (window b a z).byteArray=b ∧
    (window b a z).start=min a (min z b.size) ∧
    (window b a z).stop=min z b.size := by
  unfold window ByteArray.toByteSlice
  split <;> split <;>
    simp only [ByteSlice.byteArray,ByteSlice.start,ByteSlice.stop]
  all_goals constructor; try rfl
  all_goals constructor <;> omega
/-- Slicing retains the SAME buffer with translated absolute bounds. -/
theorem slice_window (s : ByteSlice) (a z : Nat) :
    s.slice a z=s.byteArray.toByteSlice (s.start+min a s.size) (s.start+min z s.size) := by
  have bound : s.start+min z s.size≤s.byteArray.size := by
    have h:=s.stop_le_size_byteArray;have h2:=s.start_le_stop
    simp only [ByteSlice.size];omega
  simp only [ByteSlice.slice,ByteArray.toByteSlice,bound,↓reduceDIte]
/-- A successful byte read advances the absolute cursor by exactly one. -/
theorem byte_tail (s : ByteSlice) (positive : 0<s.size) :
    s.slice 1=s.byteArray.toByteSlice (s.start+1) s.stop := by
  rw [slice_window]
  have one : min 1 s.size=1 := by omega
  have ending : s.start+s.size=s.stop := by
    have h:=s.start_le_stop;simp only [ByteSlice.size];omega
  rw [one,Nat.min_self,ending]
/-- Exact shared-buffer byte reader, retaining failure and cursor bounds. -/
theorem byte_window (s : ByteSlice) : byte s=
    if h:0<s.size then .ok (s.byteArray[s.start]'(by
      have h1:=s.start_le_stop;have h2:=s.stop_le_size_byteArray
      simp only [ByteSlice.size] at h;omega),s.byteArray.toByteSlice (s.start+1) s.stop)
    else .error ⟨s.start,"unexpected end of input"⟩ := by
  rw [byte]
  split
  · rename_i h
    rw [byte_tail s h]
    simp [ByteSlice.get]
  · rfl
/-- Both payload and caller suffix keep their exact absolute shared-buffer windows. -/
theorem take_window (s : ByteSlice) (n : Nat) : take n s=
    if n≤s.size then .ok (s.byteArray.toByteSlice s.start (s.start+n),
      s.byteArray.toByteSlice (s.start+n) s.stop)
    else .error ⟨s.start,"length exceeds enclosing input"⟩ := by
  rw [take]
  split
  · rename_i h
    rw [slice_window,slice_window]
    have ending : s.start+s.size=s.stop := by
      have hs:=s.start_le_stop;simp only [ByteSlice.size];omega
    simp [Nat.min_eq_left h,ending]
  · rfl
/-- List presentation avoids repeated array copying; equality is a Std theorem consequence. -/
theorem extract_list (b : ByteArray) (a z : Nat) :
    b.extract a z=⟨(b.data.toList.extract a z).toArray⟩ := by
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
/-- The SAME byte-slice payload, represented by its exact list of bytes. -/
theorem bytes_list (s : ByteSlice) :
    s.toByteArray=⟨(s.byteArray.data.toList.extract s.start s.stop).toArray⟩ := by
  have ending : s.start+s.size=s.stop := by
    have h:=s.start_le_stop;simp only [ByteSlice.size];omega
  rw [ByteSlice.toByteArray,ending,extract_list]
end SectorLisp.WasmBridge.ModuleCursor
#print axioms SectorLisp.WasmBridge.ModuleCursor.fields
#print axioms SectorLisp.WasmBridge.ModuleCursor.slice_window
#print axioms SectorLisp.WasmBridge.ModuleCursor.byte_tail
#print axioms SectorLisp.WasmBridge.ModuleCursor.byte_window
#print axioms SectorLisp.WasmBridge.ModuleCursor.take_window
#print axioms SectorLisp.WasmBridge.ModuleCursor.extract_list
#print axioms SectorLisp.WasmBridge.ModuleCursor.bytes_list
