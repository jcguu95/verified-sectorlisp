import SectorLispWasm.RepairedPrintReturn

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Only the returned pointer must fit the original AX encoding. This does not
bound the whole Wasm heap. Canonical result existence remains a source duty. -/
def PrintResultFits (result : Ptr) : Prop :=
  match result with
  | .atom symbol => symbol<32768
  | .cell index => index<8192

/-- Precise result narrowing, independent of total heap size. -/
theorem runtime_word16_result {result : Ptr} (fits : PrintResultFits result) :
    (X86.encodePtr result).setWidth 32=runtimeWord result := by
  cases result with
  | atom symbol =>
    change symbol<32768 at fits
    apply BitVec.eq_of_toNat_eq
    simp only [X86.encodePtr,runtimeWord,SlispCompiler.pointerWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  | cell index =>
    change index<8192 at fits
    apply BitVec.eq_of_toNat_eq
    simp only [X86.encodePtr,X86.encodeCell,runtimeWord,SlispCompiler.pointerWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

/-- The finite original PrintBuiltin result condition provides the actual narrowed
runtime result, with no assumption that PRINT returns NIL. -/
theorem print_result_word_bounded {next : Nat} {result : Ptr} (registers : AssemblyPrinter.PrintRegisters)
    (resultEq : registers.ax=X86.encodePtr result) (valid : X86.PtrInHeap next result) (fits : PrintResultFits result) :
    registerWord registers &&& (65535:I32)=runtimeWord result := by
  rw [register_low_word,resultEq,runtime_word16_result fits]

/-- The exact original window condition also provides the decoder's atom/alignment guard. -/
theorem print_result_encoded_bounded {next : Nat} {result : Ptr}
    (_valid : X86.PtrInHeap next result) (fits : PrintResultFits result) : Encodable result := by
  cases result with
  | atom symbol => exact fits
  | cell index =>
    change index<8192 at fits
    change 32768+4*index<4294967296
    omega

/-- Execute the actual post-print mask, decoder8 and require5 against the original
raw AX result. All instructions/caller returns are constructed, not assumed. -/
theorem print_result_decode_bounded (env : ListRuntime) (s : StoreRecord) (f : Frame)
    (registers : AssemblyPrinter.PrintRegisters) (next : Nat) (result : Ptr)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (resultEq : registers.ax=X86.encodePtr result) (valid : X86.PtrInHeap next result) (fits : PrintResultFits result) :
    ReduceTrans (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)]) (s,f,[const32 (runtimeWord result)]) := by
  have mask : ReduceTuple (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)])
      (s,f,[const32 (runtimeWord result),.basic (.call 8)]) := by
    have step : Reduce s f [const32 (registerWord registers),const32 65535,.basic (.binop .i32 (.i .and))]
        s f [const32 (registerWord registers &&& 65535)] := .simple (.binopSuccess rfl rfl rfl rfl)
    rw [print_result_word_bounded registers resultEq valid fits] at step
    exact reduce_append step [.basic (.call 8)]
  have decode:=decode_call_correct s f env.inst (runtimeWord result) env.decodeAddress env.requireAddress
    (encoded_pointer_valid (print_result_encoded_bounded valid fits))
    (by rw [instanceEq]; exact env.decodeBinding) (by rw [funcs]; exact env.decodeClosure)
    env.requireBinding (by rw [funcs]; exact env.requireClosure)
  have first : ReduceTrans (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)])
      (s,f,[const32 (runtimeWord result),.basic (.call 8)]) := .tail .refl mask
  exact first.trans decode

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.runtime_word16_result
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_word_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_encoded_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_decode_bounded
