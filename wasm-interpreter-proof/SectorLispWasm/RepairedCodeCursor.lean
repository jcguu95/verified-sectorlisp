import SectorLispWasm.RepairedImage
import SectorLispWasm.RepairedRawCodeWindows
import SectorLispWasm.ModuleCursor
set_option maxRecDepth 100000
namespace SectorLisp.WasmBridge.RepairedCodeCursor
open Wasm Wasm.Binary RepairedRawCodeWindows
/-- Size of the exact flat presentation, already linked to the shipped bytes. -/
theorem buffer_size : RepairedImage.bytes.size=4603 := by decide +kernel
/-- The shared buffer never changes when the input cursor is clamped. -/
theorem buffer (a z : Nat) : (window a z).byteArray=RepairedImage.bytes :=
  (ModuleCursor.fields RepairedImage.bytes a z).1
theorem buffer_slice (a z i j : Nat) : (window a z).byteArray.toByteSlice i j=RepairedImage.bytes.toByteSlice i j :=
  congrArg (fun b : ByteArray=>b.toByteSlice i j) (buffer a z)
theorem start (a z : Nat) : (window a z).start=min a (min z 4603) := by
  change (ModuleCursor.window RepairedImage.bytes a z).start=min a (min z 4603)
  rw [(ModuleCursor.fields RepairedImage.bytes a z).2.1,buffer_size]
theorem stop (a z : Nat) : (window a z).stop=min z 4603 := by
  change (ModuleCursor.window RepairedImage.bytes a z).stop=min z 4603
  rw [(ModuleCursor.fields RepairedImage.bytes a z).2.2,buffer_size]
theorem size (a z : Nat) : (window a z).size=min z 4603-min a (min z 4603) := by
  rw [ByteSlice.size,start,stop]
/-- Actual byte reader as a total equation on original-buffer absolute cursors. -/
theorem byte_window (a z : Nat) : byte (window a z)=
    if h:0<min z 4603-min a (min z 4603) then
      .ok (RepairedImage.bytes[min a (min z 4603)]'(by rw [buffer_size];omega),
        window (min a (min z 4603)+1) (min z 4603))
    else .error ⟨min a (min z 4603),"unexpected end of input"⟩ := by
  have h:=ModuleCursor.byte_window (window a z)
  simp only [start a z,stop a z,size a z] at h
  simp only [buffer_slice,buffer] at h
  simpa only [RepairedRawCodeWindows.window] using h
/-- Actual take reader keeps both its payload and remaining caller windows. -/
theorem take_window (a z n : Nat) : take n (window a z)=
    if n≤min z 4603-min a (min z 4603) then
      .ok (window (min a (min z 4603)) (min a (min z 4603)+n),
        window (min a (min z 4603)+n) (min z 4603))
    else .error ⟨min a (min z 4603),"length exceeds enclosing input"⟩ := by
  have h:=ModuleCursor.take_window (window a z) n
  simp only [start a z,stop a z,size a z] at h
  simp only [buffer_slice] at h
  simpa only [RepairedRawCodeWindows.window] using h
end SectorLisp.WasmBridge.RepairedCodeCursor
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.buffer_size
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.buffer
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.start
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.stop
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.size
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.byte_window
#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.take_window

#print axioms SectorLisp.WasmBridge.RepairedCodeCursor.buffer_slice
