import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluatorPrintState
import SectorLispWasm.DecodeGuard

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The original16bit representation agrees with the actual32bit runtime word
under the explicit original heap-window bound. Merely being allocated in an
arbitrarily large Wasm heap does not justify narrowing the result to16bits. -/
theorem runtime_word16 {next : Nat} {p : Ptr} (valid : X86.PtrInHeap next p) (window : next≤8192) :
    (X86.encodePtr p).setWidth 32=runtimeWord p := by
  cases p with
  | atom symbol =>
    change symbol<32768 at valid
    apply BitVec.eq_of_toNat_eq
    simp only [X86.encodePtr,runtimeWord,SlispCompiler.pointerWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  | cell index =>
    change index<next at valid
    apply BitVec.eq_of_toNat_eq
    simp only [X86.encodePtr,X86.encodeCell,runtimeWord,SlispCompiler.pointerWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

/-- Environment-register initialization narrows a raw runtime pointer exactly
as the original word ABI does, even when the32-bit pointer is outside that window. -/
theorem runtime_low_word (p : Ptr) : runtimeWord p &&& (65535:I32)=(X86.encodePtr p).setWidth 32 := by
  cases p with
  | atom symbol =>
    apply BitVec.eq_of_toNat_eq
    simp only [runtimeWord,SlispCompiler.pointerWord,X86.encodePtr,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
    change (symbol%4294967296) &&& (2^16-1)=(symbol%65536)%4294967296
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  | cell index =>
    apply BitVec.eq_of_toNat_eq
    simp only [runtimeWord,SlispCompiler.pointerWord,X86.encodePtr,X86.encodeCell,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
    change ((32768+4*index)%4294967296) &&& (2^16-1)=((32768+4*index)%65536)%4294967296
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- Exact packed-register expression in Apply19 PRINT initialization. -/
theorem print_initial_registers (environment : Ptr) :
    (28:I32) ||| ((runtimeWord environment &&& 65535) <<< (16:I32))=
      registerWord ⟨28,X86.encodePtr environment⟩ := by
  rw [runtime_low_word]
  rfl

/-- The actual65535 mask extracts exactly the original AX from packed AX/DX. -/
theorem register_low_word (registers : AssemblyPrinter.PrintRegisters) :
    registerWord registers &&& (65535:I32)=registers.ax.setWidth 32 := by
  have low : (registerWord registers).setWidth 16=registers.ax := by
    simp [registerWord,BitVec.setWidth_shiftLeft_of_le (by decide : 16≤32)]
  have masked:=BitVec.and_setWidth_allOnes 16 16 (registerWord registers)
  change registerWord registers &&& (65535:I32)=0#16++(registerWord registers).setWidth 16 at masked
  rw [masked,low]
  apply BitVec.eq_of_toNat_eq
  simp
  have bound:=registers.ax.isLt
  omega

/-- The finite original PrintBuiltin result condition provides the actual narrowed
runtime result, with no assumption that PRINT returns NIL. -/
theorem print_result_word {next : Nat} {result : Ptr} (registers : AssemblyPrinter.PrintRegisters)
    (resultEq : registers.ax=X86.encodePtr result) (valid : X86.PtrInHeap next result) (window : next≤8192) :
    registerWord registers &&& (65535:I32)=runtimeWord result := by
  rw [register_low_word,resultEq,runtime_word16 valid window]

/-- The exact original window condition also provides the decoder's atom/alignment guard. -/
theorem print_result_encoded {next : Nat} {result : Ptr}
    (valid : X86.PtrInHeap next result) (window : next≤8192) : Encodable result := by
  cases result with
  | atom symbol => exact valid
  | cell index =>
    change index<next at valid
    change 32768+4*index<4294967296
    omega

/-- Execute the actual post-print mask, decoder8 and require5 against the original
raw AX result. All instructions/caller returns are constructed, not assumed. -/
theorem print_result_decode (env : ListRuntime) (s : StoreRecord) (f : Frame)
    (registers : AssemblyPrinter.PrintRegisters) (next : Nat) (result : Ptr)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (resultEq : registers.ax=X86.encodePtr result) (valid : X86.PtrInHeap next result) (window : next≤8192) :
    ReduceTrans (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)]) (s,f,[const32 (runtimeWord result)]) := by
  have mask : ReduceTuple (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)])
      (s,f,[const32 (runtimeWord result),.basic (.call 8)]) := by
    have step : Reduce s f [const32 (registerWord registers),const32 65535,.basic (.binop .i32 (.i .and))]
        s f [const32 (registerWord registers &&& 65535)] := .simple (.binopSuccess rfl rfl rfl rfl)
    rw [print_result_word registers resultEq valid window] at step
    exact reduce_append step [.basic (.call 8)]
  have decode:=decode_call_correct s f env.inst (runtimeWord result) env.decodeAddress env.requireAddress
    (encoded_pointer_valid (print_result_encoded valid window))
    (by rw [instanceEq]; exact env.decodeBinding) (by rw [funcs]; exact env.decodeClosure)
    env.requireBinding (by rw [funcs]; exact env.requireClosure)
  have first : ReduceTrans (s,f,[const32 (registerWord registers),const32 65535,
      .basic (.binop .i32 (.i .and)),.basic (.call 8)])
      (s,f,[const32 (runtimeWord result),.basic (.call 8)]) := .tail .refl mask
  exact first.trans decode

/-- The full PRINT primitive fragment, including actual final narrowing/decoder.
The preceding Apply19 dispatch and register-local controls are separate duties. -/
def builtinPrintCode (arguments first environment : Ptr) : List AdministrativeInstruction :=
  argumentsPrintCode arguments first ⟨28,X86.encodePtr environment⟩++
    [const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8)]

/-- Every finite original PrintBuiltin certificate supplies this COMPLETE real
primitive fragment and typed result, full evaluator state and ordered observations.
The original heap-window/resource bound is explicit; no NIL result or future run
is assumed. Full Apply19 dispatch remains outside this fragment. -/
theorem evaluation_print_builtin (env : EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (semantic out : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : EvalMemory semantic m) (printMemory : PrintMemory semantic names m)
    (arguments first environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names semantic arguments first environment out result events cost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst) (enough : cost≤fuel) (window : semantic.data.next≤8192)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions ⟨s,caller,builtinPrintCode arguments first environment,w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
    EvaluatorState env out.data.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost)
      cache pending scratch hits s' m ∧ EvalMemory out m ∧ EvaluationEffects w w' events ∧ PrintStoreFrame s s' := by
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  subst out; subst events
  simp only [List.length_map] at outputRoom eventRoom
  obtain ⟨actions,s',w',run,final,represented,effects,frame⟩:=evaluation_print_arguments env printer b bindings
    semantic names m memory printMemory arguments first ⟨28,X86.encodePtr environment⟩ registers requests cost child
    fuel finish steps cache pending scratch hits s caller w state instanceEq enough noMutations outputRoom eventRoom
  have returned:=print_result_decode printer s' caller registers semantic.data.next result
    (instanceEq.trans bindings.instEq.symm) (final.funcs.trans bindings.funcs.symm) resultEq valid window
  obtain ⟨decodeActions,decodeRun,_⟩:=browser_run_of_reduceTrans returned b w'
  have full:=browser_run_trans
    (browser_run_append run [const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8)]) decodeRun
  exact ⟨_,s',w',full,final,represented,effects,frame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.runtime_word16
#print axioms SectorLisp.WasmBridge.RepairedReader.register_low_word
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_word
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_decode

#print axioms SectorLisp.WasmBridge.RepairedReader.runtime_low_word
#print axioms SectorLisp.WasmBridge.RepairedReader.print_initial_registers

#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_print_builtin
