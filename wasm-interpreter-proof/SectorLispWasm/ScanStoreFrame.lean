import SectorLispWasm.ScanPreserves

namespace SectorLisp.WasmBridge
open Wasm

/-- Scanner writes are confined to fuel, steps, raw cache and normalized pending globals. -/
def ScanStoreFrame (s s' : StoreRecord) : Prop :=
  ∀ j, j≠3 → j≠4 → j≠7 → j≠8 → s'.globals[j]?=s.globals[j]?

theorem ScanStoreFrame.trans {s s' s'' : StoreRecord} (first : ScanStoreFrame s s') (next : ScanStoreFrame s' s'') :
    ScanStoreFrame s s'' := by
  intro j h3 h4 h7 h8
  exact (next j h3 h4 h7 h8).trans (first j h3 h4 h7 h8)

/-- The exact native iteration store retains every global outside its four real writes. -/
theorem scan_next_store_frame (env : ScanRuntime) (s : StoreRecord) (m : Memory) (fuel scratch : Nat)
    (steps cache : I32) (pending : X86.Byte) (token : List X86.Byte) (key : X86.BiosKey) :
    ScanStoreFrame s (scanNextStore env s m fuel scratch steps cache pending token key) := by
  have append (s : StoreRecord) (m : Memory) (scratch length old : I32) :
      (scratchAppendStore s m scratch length old).globals=s.globals := by
    simp only [scratchAppendStore,ensureStore,updSMem]
    split <;> rfl
  have prepare (s : StoreRecord) : (scanPreparedStore s m scratch token pending).globals=s.globals := by
    unfold scanPreparedStore
    split
    · rfl
    · exact append s m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)
  intro j h3 h4 h7 h8
  unfold scanNextStore scanReadStore
  rw [env.cacheIndex,global_write_other _ 8 j _ _ h8.symm,global_write_other _ 7 j _ _ h7.symm,prepare]
  unfold scanTickStore tickStore
  rw [global_write_other _ 4 j _ _ h4.symm,global_write_other _ 3 j _ _ h3.symm]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanStoreFrame.trans
#print axioms SectorLisp.WasmBridge.scan_next_store_frame
