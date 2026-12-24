import SectorLispWasm.CollectCorrect
import SectorLisp.AssemblyCarFirstGc

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual full native Wasm collect realizes the existing canonical car-first GC profile,
and therefore an existing HeapCollect derivation, with exact root/frontier and finite state.
This does not equate arbitrary mixed-order collection results. -/
theorem collect_refines_car_first {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base) (valid : CopyPtrValid base p)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CopyRuntimeState env src src mark base base fuel steps s m)
    (budget : 3*v.cells+1 ≤ fuel) (space : base+v.cells ≤ env.limit)
    (b : HostBindings) (caller : Frame) (same : caller.inst = env.inst) (world : HostWorld)
    (address : Nat) (binding : env.inst.funcs[16]? = some address)
    (closure : env.funcs[address]? = some
      (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ out : Heap, ∃ next : Nat, ∃ root : Ptr, ∃ used : Nat, ∃ s' : StoreRecord,
      ∃ m' : Memory, ∃ w' : HostWorld, ∃ acts,
      AssemblyLisp.CarFirstHeapCollect mark src base p out next root ∧
      C.HeapCollect mark src base p out next root ∧
      BrowserRun b acts
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],world⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      CollectedState env out next (fuel-used) (steps+BitVec.ofNat 32 used) s' m' ∧
      1 ≤ used ∧ used ≤ 3*v.cells+1 ∧ next ≤ mark+v.cells := by
  obtain ⟨r,used,s',m',w',acts,copied,run,post,usedLower,usedUpper,lower,upper⟩ :=
    collect_correct represented validSource valid fuel steps s m state (v.depth+1) (by omega)
      budget space b caller same world address binding closure
  have source : AssemblyLisp.CarFirstHeapCollect mark src base p
      (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
      (mapPtr (C.renumber mark base) r.root) := .run represented copied
  exact ⟨_,_,_,used,s',m',w',acts,source,AssemblyLisp.car_first_heap_collect_erases source,
    run,post,usedLower,usedUpper,by omega⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.collect_refines_car_first
