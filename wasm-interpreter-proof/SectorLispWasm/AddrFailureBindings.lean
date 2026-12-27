import SectorLispWasm.AddrAtom
import SectorLispWasm.DecodeFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Actual address/decoder/require bindings, extended with the real abort import.
No execution or future failure is contained in this resource. -/
structure AddrFailureRuntime extends AddrRuntime where
  abortAddress : Nat
  abortBinding : inst.funcs[4]?=some abortAddress
  abortClosure : funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))

/-- Retain the exact pending abort through decoder8 native invocation, reusing
the existing invalid-body proof. No successful host reply is supplied. -/
theorem decode_call_failure (env : AddrFailureRuntime) (s : StoreRecord) (caller : Frame) (p : I32)
    (instEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (notAtom : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
    AbortPath s caller [const32 p,.basic (.call 8)] 6 p := by
  have body := decode_invalid_body_abort s ⟨[.int32 p]++nZeros [],env.inst⟩ p env.requireAddress env.abortAddress
    rfl notAtom unaligned env.requireBinding (by rw [funcs];exact env.requireClosure)
    env.abortBinding (by rw [funcs];exact env.abortClosure)
  simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
    call_native_abort_path s caller env.inst 8 env.decodeAddress [.i32] [.i32] [] FieldBody.decode
      [.int32 p] 6 p (by rw [instEq];exact env.decodeBinding) (by rw [funcs];exact env.decodeClosure) rfl body

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.decode_call_failure
