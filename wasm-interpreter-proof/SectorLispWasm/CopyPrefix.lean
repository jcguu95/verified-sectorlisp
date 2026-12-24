import SectorLispWasm.CopyGuard

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Exact original recursive prefix, retaining hit, guard, address and both field loads. -/
theorem copy_recursive_prefix_exact : toEList (CopyBody.recurseCode.take 20) =
    toEList (CopyBody.recurseCode.take 8) ++ copyAddressCode ++ copyLoadCode := by decide +kernel

/-- Complete original prefix reaches the two saved fields before either recursive call. -/
theorem copy_recursive_entry (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (m : Memory) (heap : Heap) (next index : Nat) (base : I32) (p q : Ptr)
    (hitAddress requireAddress : Nat)
    (indexFits : index < 4294967296)
    (saved : f.locs[3]? = some (.int32 (BitVec.ofNat 32 index)))
    (limit : f.locs[1]? = some (.int32 base)) (room : index < base.toNat)
    (locals : 6 < f.locs.length)
    (hitBinding : f.inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (stored : HeapStored heap next (memoryView m.data)) (allocated : index < next)
    (found : heap index = some (p,q)) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList (CopyBody.recurseCode.take 20),w⟩
      ⟨s,copyFieldsFrame (setLocalFrame f 4 (.int32 (BitVec.ofNat 32 (cellAddress index)))) p q,[],
        {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
  let f1 := setLocalFrame f 4 (.int32 (BitVec.ofNat 32 (cellAddress index)))
  have actualRoom : (BitVec.ofNat 32 index).toNat < base.toNat := by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt indexFits] using room
  obtain ⟨guardActs,guard⟩ := copy_recursive_guard b s f w (BitVec.ofNat 32 index) base
    hitAddress requireAddress saved limit actualRoom hitBinding hitClosure requireBinding requireClosure
  have guardRest := browser_run_append guard (copyAddressCode ++ copyLoadCode)
  have address := copy_address_execution s f index saved (by omega)
  have savedAddress : f1.locs[4]? = some (.int32 (BitVec.ofNat 32 (cellAddress index))) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self (by omega : 4 < f.locs.length)
  have localCount : 6 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have loads := copy_load_execution s f1 m heap next index p q savedAddress localCount
    binding memory stored allocated found fits capacity
  have addressRest : ReduceTrans (s,f,copyAddressCode ++ copyLoadCode) (s,f1,copyLoadCode) := by
    simpa only [List.nil_append] using reduceTrans_append address copyLoadCode
  obtain ⟨fieldActs,fields,_⟩ := browser_run_of_reduceTrans (addressRest.trans loads) b
    {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}
  have guarded : BrowserRun b guardActs ⟨s,f,toEList (CopyBody.recurseCode.take 20),w⟩
      ⟨s,f,copyAddressCode ++ copyLoadCode,{w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
    rw [copy_recursive_prefix_exact]
    simpa only [appendBrowserConfig,List.append_assoc,List.nil_append] using guardRest
  exact ⟨_,browser_run_trans guarded fields⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_recursive_prefix_exact
#print axioms SectorLisp.WasmBridge.copy_recursive_entry
