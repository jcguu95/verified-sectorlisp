import SectorLispWasm.RawCodeWindows
import SectorLispWasm.ModuleCursor
set_option maxRecDepth 100000
namespace SectorLisp.WasmBridge.CodeCursor
open Wasm Wasm.Binary RawCodeWindows
/-- Size of the exact flat presentation, already linked to the shipped bytes. -/
theorem buffer_size : ModuleImage.bytes.size=4604 := by decide +kernel
/-- The shared buffer never changes when the input cursor is clamped. -/
theorem buffer (a z : Nat) : (window a z).byteArray=ModuleImage.bytes :=
  (ModuleCursor.fields ModuleImage.bytes a z).1
theorem buffer_slice (a z i j : Nat) : (window a z).byteArray.toByteSlice i j=ModuleImage.bytes.toByteSlice i j :=
  congrArg (fun b : ByteArray=>b.toByteSlice i j) (buffer a z)
theorem start (a z : Nat) : (window a z).start=min a (min z 4604) := by
  change (ModuleCursor.window ModuleImage.bytes a z).start=min a (min z 4604)
  rw [(ModuleCursor.fields ModuleImage.bytes a z).2.1,buffer_size]
theorem stop (a z : Nat) : (window a z).stop=min z 4604 := by
  change (ModuleCursor.window ModuleImage.bytes a z).stop=min z 4604
  rw [(ModuleCursor.fields ModuleImage.bytes a z).2.2,buffer_size]
theorem size (a z : Nat) : (window a z).size=min z 4604-min a (min z 4604) := by
  rw [ByteSlice.size,start,stop]
/-- Actual byte reader as a total equation on original-buffer absolute cursors. -/
theorem byte_window (a z : Nat) : byte (window a z)=
    if h:0<min z 4604-min a (min z 4604) then
      .ok (ModuleImage.bytes[min a (min z 4604)]'(by rw [buffer_size];omega),
        window (min a (min z 4604)+1) (min z 4604))
    else .error ⟨min a (min z 4604),"unexpected end of input"⟩ := by
  have h:=ModuleCursor.byte_window (window a z)
  simp only [start a z,stop a z,size a z] at h
  simp only [buffer_slice,buffer] at h
  simpa only [RawCodeWindows.window] using h
/-- Actual take reader keeps both its payload and remaining caller windows. -/
theorem take_window (a z n : Nat) : take n (window a z)=
    if n≤min z 4604-min a (min z 4604) then
      .ok (window (min a (min z 4604)) (min a (min z 4604)+n),
        window (min a (min z 4604)+n) (min z 4604))
    else .error ⟨min a (min z 4604),"length exceeds enclosing input"⟩ := by
  have h:=ModuleCursor.take_window (window a z) n
  simp only [start a z,stop a z,size a z] at h
  simp only [buffer_slice] at h
  simpa only [RawCodeWindows.window] using h
end SectorLisp.WasmBridge.CodeCursor
#print axioms SectorLisp.WasmBridge.CodeCursor.buffer_size
#print axioms SectorLisp.WasmBridge.CodeCursor.buffer
#print axioms SectorLisp.WasmBridge.CodeCursor.start
#print axioms SectorLisp.WasmBridge.CodeCursor.stop
#print axioms SectorLisp.WasmBridge.CodeCursor.size
#print axioms SectorLisp.WasmBridge.CodeCursor.byte_window
#print axioms SectorLisp.WasmBridge.CodeCursor.take_window

#print axioms SectorLisp.WasmBridge.CodeCursor.buffer_slice
