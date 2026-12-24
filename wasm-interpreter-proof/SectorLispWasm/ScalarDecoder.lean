import SectorLispWasm.Decoder
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.ScalarDecoder
open Wasm Wasm.Binary
/-- Constant payload rewrite for the SAME scalar leaf reader. -/
theorem leaf_const : Decoder.leaf (65:UInt8)=(do return .const (.int32 (← i32))) := by rfl

/-- Actual numeric dispatch at69 is uniform over every input cursor. -/
theorem numeric_eqz (s : ByteSlice) : numericPayload (69:UInt8) s=.ok (.testop .i32 .eqz,s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_eqz : Decoder.leaf (69:UInt8)=(fun s=>.ok (.testop .i32 .eqz,s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_eqz s

/-- Actual numeric dispatch at70 is uniform over every input cursor. -/
theorem numeric_eq (s : ByteSlice) : numericPayload (70:UInt8) s=.ok (.relop .i32 (.i .eq),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_eq : Decoder.leaf (70:UInt8)=(fun s=>.ok (.relop .i32 (.i .eq),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_eq s

/-- Actual numeric dispatch at71 is uniform over every input cursor. -/
theorem numeric_ne (s : ByteSlice) : numericPayload (71:UInt8) s=.ok (.relop .i32 (.i .ne),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_ne : Decoder.leaf (71:UInt8)=(fun s=>.ok (.relop .i32 (.i .ne),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_ne s

/-- Actual numeric dispatch at73 is uniform over every input cursor. -/
theorem numeric_lt_u (s : ByteSlice) : numericPayload (73:UInt8) s=.ok (.relop .i32 (.i (.lt .u)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_lt_u : Decoder.leaf (73:UInt8)=(fun s=>.ok (.relop .i32 (.i (.lt .u)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_lt_u s

/-- Actual numeric dispatch at75 is uniform over every input cursor. -/
theorem numeric_gt_u (s : ByteSlice) : numericPayload (75:UInt8) s=.ok (.relop .i32 (.i (.gt .u)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_gt_u : Decoder.leaf (75:UInt8)=(fun s=>.ok (.relop .i32 (.i (.gt .u)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_gt_u s

/-- Actual numeric dispatch at77 is uniform over every input cursor. -/
theorem numeric_le_u (s : ByteSlice) : numericPayload (77:UInt8) s=.ok (.relop .i32 (.i (.le .u)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_le_u : Decoder.leaf (77:UInt8)=(fun s=>.ok (.relop .i32 (.i (.le .u)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_le_u s

/-- Actual numeric dispatch at78 is uniform over every input cursor. -/
theorem numeric_ge_s (s : ByteSlice) : numericPayload (78:UInt8) s=.ok (.relop .i32 (.i (.ge .s)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_ge_s : Decoder.leaf (78:UInt8)=(fun s=>.ok (.relop .i32 (.i (.ge .s)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_ge_s s

/-- Actual numeric dispatch at79 is uniform over every input cursor. -/
theorem numeric_ge_u (s : ByteSlice) : numericPayload (79:UInt8) s=.ok (.relop .i32 (.i (.ge .u)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_ge_u : Decoder.leaf (79:UInt8)=(fun s=>.ok (.relop .i32 (.i (.ge .u)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_ge_u s

/-- Actual numeric dispatch at106 is uniform over every input cursor. -/
theorem numeric_add (s : ByteSlice) : numericPayload (106:UInt8) s=.ok (.binop .i32 (.i .add),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_add : Decoder.leaf (106:UInt8)=(fun s=>.ok (.binop .i32 (.i .add),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_add s

/-- Actual numeric dispatch at107 is uniform over every input cursor. -/
theorem numeric_sub (s : ByteSlice) : numericPayload (107:UInt8) s=.ok (.binop .i32 (.i .sub),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_sub : Decoder.leaf (107:UInt8)=(fun s=>.ok (.binop .i32 (.i .sub),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_sub s

/-- Actual numeric dispatch at108 is uniform over every input cursor. -/
theorem numeric_mul (s : ByteSlice) : numericPayload (108:UInt8) s=.ok (.binop .i32 (.i .mul),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_mul : Decoder.leaf (108:UInt8)=(fun s=>.ok (.binop .i32 (.i .mul),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_mul s

/-- Actual numeric dispatch at113 is uniform over every input cursor. -/
theorem numeric_and (s : ByteSlice) : numericPayload (113:UInt8) s=.ok (.binop .i32 (.i .and),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_and : Decoder.leaf (113:UInt8)=(fun s=>.ok (.binop .i32 (.i .and),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_and s

/-- Actual numeric dispatch at114 is uniform over every input cursor. -/
theorem numeric_or (s : ByteSlice) : numericPayload (114:UInt8) s=.ok (.binop .i32 (.i .or),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_or : Decoder.leaf (114:UInt8)=(fun s=>.ok (.binop .i32 (.i .or),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_or s

/-- Actual numeric dispatch at116 is uniform over every input cursor. -/
theorem numeric_shl (s : ByteSlice) : numericPayload (116:UInt8) s=.ok (.binop .i32 (.i .shl),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_shl : Decoder.leaf (116:UInt8)=(fun s=>.ok (.binop .i32 (.i .shl),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_shl s

/-- Actual numeric dispatch at118 is uniform over every input cursor. -/
theorem numeric_shr_u (s : ByteSlice) : numericPayload (118:UInt8) s=.ok (.binop .i32 (.i (.shr .u)),s) := by
  simp [numericPayload,Bind.bind,StateT.bind,MonadState.get,getThe,MonadStateOf.get,
    StateT.get,Pure.pure,Except.bind,Except.pure]
  cbv
/-- Constant-opcode equation for the actual leaf reader, not a replacement grammar. -/
theorem leaf_shr_u : Decoder.leaf (118:UInt8)=(fun s=>.ok (.binop .i32 (.i (.shr .u)),s)) := by
  funext s
  simpa [Decoder.leaf] using numeric_shr_u s
end SectorLisp.WasmBridge.ScalarDecoder
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_const
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_eqz
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_eqz
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_eq
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_eq
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_ne
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_ne
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_lt_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_lt_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_gt_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_gt_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_le_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_le_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_ge_s
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_ge_s
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_ge_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_ge_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_add
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_add
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_sub
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_sub
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_mul
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_mul
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_and
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_and
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_or
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_or
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_shl
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_shl
#print axioms SectorLisp.WasmBridge.ScalarDecoder.numeric_shr_u
#print axioms SectorLisp.WasmBridge.ScalarDecoder.leaf_shr_u
