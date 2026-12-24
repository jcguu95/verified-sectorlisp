import SectorLispWasm.ScratchMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual appendCheck implements the original appendTokenByte specification.
It constructs the machine path, resulting scratch bytes and length; no future scan run is assumed. -/
theorem scan_append_refines (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (m : Memory) (scratch : Nat) (token : List X86.Byte) (pending : X86.Byte)
    (h : ScanAppendContext s f m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length)))
    (savedOld : f.locs[1]? = some (.int32 (extendedByte pending)))
    (locals : 0 < f.locs.length) (stored : TokenStored m scratch token)
    (nowrap : scratch+token.length+1+65535 < 4294967296) :
    ∃ acts, ∃ s' f' m', BrowserRun b acts ⟨s,f,toEList ScanBody.appendCheck,w⟩ ⟨s',f',[],w⟩ ∧
      s'.mems[0]? = some m' ∧ TokenStored m' scratch (X86.appendTokenByte pending token) ∧
      f'.locs[0]? = some (.int32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length)) ∧
      f'.locs[1]? = some (.int32 (extendedByte pending)) ∧ f'.inst = f.inst ∧
      s'.globals = s.globals ∧ s'.funcs = s.funcs ∧ s'.tables = s.tables := by
  have pendingNat : (extendedByte pending).toNat=pending.toNat := by
    have bound := pending.isLt
    simp only [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show pending.toNat < 4294967296 by omega)]
  by_cases space : pending.toNat ≤ 32
  · have machineSpace : (extendedByte pending).toNat ≤ 32 := by rw [pendingNat]; exact space
    obtain ⟨acts,run,_⟩ := browser_run_of_reduceTrans (scan_append_space s f (extendedByte pending) savedOld machineSpace) b w
    refine ⟨acts,s,f,m,run,h.memoryLookup,?_,?_,savedOld,rfl,rfl,rfl,rfl⟩
    · simpa only [X86.appendTokenByte,space,ite_true] using stored
    · simpa only [X86.appendTokenByte,space,ite_true] using savedLength
  · have nonspace : 32 < (extendedByte pending).toNat := by rw [pendingNat]; omega
    let s1 := scratchAppendStore s m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)
    let m1 := scratchAppendMemory m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)
    let f1 := setLocalFrame f 0 (.int32 (BitVec.ofNat 32 token.length+1))
    obtain ⟨acts,run,_⟩ := browser_run_of_reduceTrans
      (scan_append_nonspace s f m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)
        h savedLength savedOld locals nonspace) b w
    obtain ⟨memory,globals,functions,tables⟩ := scratchAppendStore_observations s f m
      (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending) h
    have lengthWord : BitVec.ofNat 32 token.length+1 = BitVec.ofNat 32 (token.length+1) := by
      change BitVec.ofNat 32 token.length+BitVec.ofNat 32 1 = _
      rw [←BitVec.ofNat_add]
    have resultLength : f1.locs[0]? = some (.int32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length)) := by
      simp only [f1,setLocalFrame,lengthWord,X86.appendTokenByte,space,ite_false,List.length_append,List.length_cons,List.length_nil]
      exact List.getElem?_set_self locals
    have retainedOld : f1.locs[1]? = some (.int32 (extendedByte pending)) := by
      rw [show f1.locs[1]?=f.locs[1]? from setLocalFrame_other f 0 1 _ (by decide)]; exact savedOld
    refine ⟨acts,s1,f1,m1,run,memory,?_,resultLength,retainedOld,rfl,globals,functions,tables⟩
    simpa only [X86.appendTokenByte,space,ite_false,m1] using
      scratch_append_token m scratch token pending h.pages stored h.wholePages nowrap

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_append_refines
