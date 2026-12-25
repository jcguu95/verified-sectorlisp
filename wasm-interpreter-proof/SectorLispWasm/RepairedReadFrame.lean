import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadObjectAtom
import SectorLispWasm.AllocFull
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Complete READ writes only heap count1, atom frontier2, fuel3, steps4,
cache7 and pending8. Every other actual global, including initial0/hits11, is retained. -/
def ReaderStoreFrame (s s' : StoreRecord) : Prop :=
  ∀ index, index≠1 → index≠2 → index≠3 → index≠4 → index≠7 → index≠8 →
    s'.globals[index]?=s.globals[index]?

theorem ReaderStoreFrame.trans {s s' s'' : StoreRecord}
    (first : ReaderStoreFrame s s') (next : ReaderStoreFrame s' s'') : ReaderStoreFrame s s'' := by
  intro index h1 h2 h3 h4 h7 h8
  exact (next index h1 h2 h3 h4 h7 h8).trans (first index h1 h2 h3 h4 h7 h8)

theorem ReaderStoreFrame.ofScan {s s' : StoreRecord} (frame : ScanStoreFrame s s') :
    ReaderStoreFrame s s' := by
  intro index _ _ h3 h4 h7 h8; exact frame index h3 h4 h7 h8

/-- The actual tick store preserves all non-reader globals. -/
theorem reader_tick_frame (env : ReadRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) :
    ReaderStoreFrame s (scanTickStore env.toScanRuntime s fuel steps) := by
  intro index _ _ h3 h4 _ _
  unfold scanTickStore tickStore
  rw [global_write_other _ 4 index _ _ h4.symm,global_write_other _ 3 index _ _ h3.symm]

/-- The actual intern store writes cache7 and, only on creation, frontier2. -/
theorem reader_intern_frame (s : StoreRecord) (m : Memory) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat) (cache frontier : Global) :
    ReaderStoreFrame s (internResultStore s m token records finish cache frontier) := by
  intro index _ h2 _ _ h7 _
  unfold internResultStore
  split
  · exact global_write_other _ 7 index _ _ h7.symm
  · rw [global_write_other _ 2 index _ _ h2.symm]
    exact global_write_other _ 7 index _ _ h7.symm

/-- Complete actual object29 atomic/intern result preserves all other globals. -/
theorem reader_atom_frame (env : ReadRuntime) (s : StoreRecord) (m : Memory) (fuel finish : Nat)
    (steps cache : I32) (token : List X86.Byte) (dynamic : List (Nat × List X86.Byte)) :
    ReaderStoreFrame s (readObjectAtomStore env s m fuel finish steps cache token dynamic) := by
  exact (reader_tick_frame env s fuel steps).trans (reader_intern_frame _ m token _ finish _ _)

/-- Full actual allocation store writes only its three concrete count/fuel/steps indices. -/
theorem reader_allocation_global_frame (s : StoreRecord) (inst : Instance) (m : Memory) (count : Nat)
    (h : AllocContext s inst m count) (p q : Ptr) (index : Nat)
    (countOther : h.countIndex≠index) (fuelOther : h.fuelIndex≠index) (stepsOther : h.stepsIndex≠index) :
    (fullAllocStore s m count h p q).globals[index]?=s.globals[index]? := by
  let ticked:=tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let ensured:=ensureStore ticked m (allocEnd count)
  change (writeGlobal _ h.countIndex h.countGlobal _).globals[index]?=_
  rw [global_write_other _ h.countIndex index _ _ countOther]
  change ensured.globals[index]?=s.globals[index]?
  rw [(ensureStore_fields ticked m (allocEnd count)).2.2]
  dsimp only [ticked,tickStore]
  rw [global_write_other _ h.stepsIndex index _ _ stepsOther,
    global_write_other _ h.fuelIndex index _ _ fuelOther]

end SectorLisp.WasmBridge.RepairedReader

#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderStoreFrame.trans

#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderStoreFrame.ofScan

#print axioms SectorLisp.WasmBridge.RepairedReader.reader_tick_frame

#print axioms SectorLisp.WasmBridge.RepairedReader.reader_intern_frame

#print axioms SectorLisp.WasmBridge.RepairedReader.reader_atom_frame

#print axioms SectorLisp.WasmBridge.RepairedReader.reader_allocation_global_frame
