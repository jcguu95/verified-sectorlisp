import SectorLispWasm.CopyOldCall

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler SlispCompiler.Wasm

/-- Actual subtract/shift calculation recovers the source cell index under the encoding bound. -/
theorem copy_index_source (index : Nat) (bound : 32768+4*index < 4294967296) :
    (copyIndex (runtimeWord (.cell index))).toNat = index := by
  have enc : Encodable (.cell index) := bound
  have tag : (32768 : I32) ≤ runtimeWord (.cell index) := by
    change (32768 : I32).toNat ≤ (runtimeWord (.cell index)).toNat
    rw [runtimeWord_toNat enc]
    simp [pointerWord]
  simp only [copyIndex,BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le tag,
    runtimeWord_toNat enc,pointerWord]
  simp [Nat.shiftRight_eq_div_pow]

/-- Encodable cells always take the real non-atom branch. -/
theorem copy_cell_tag (index : Nat) (bound : 32768+4*index < 4294967296) :
    32768 ≤ (runtimeWord (.cell index)).toNat := by
  rw [runtimeWord_toNat (show Encodable (.cell index) from bound)]
  simp [pointerWord]

/-- Source-index form of the complete old-pointer call, with its actual tick/hit/caller result. -/
theorem copy_old_source_call (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (w : HostWorld) (mark base index address hitAddress : Nat)
    (h : CopyTickContext s inst) (bound : 32768+4*index < 4294967296)
    (markFits : mark < 4294967296) (old : index < mark)
    (binding : caller.inst.funcs[15]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body))
    (hitBinding : inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord (.cell index)),.basic (.call 15)],w⟩
      ⟨tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,
        caller,[const32 (runtimeWord (.cell index))],
        {w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := by
  apply copy_old_call b s caller inst w (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base)
    (runtimeWord (.cell index)) address hitAddress h (copy_cell_tag index bound)
    ?_ binding closure hitBinding hitClosure
  rw [copy_index_source index bound]
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt markFits] using old

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_index_source
#print axioms SectorLisp.WasmBridge.copy_cell_tag
#print axioms SectorLisp.WasmBridge.copy_old_source_call
