import SectorLispWasm.EqTokenCorrect
import SectorLispWasm.NameModel
import SectorLispWasm.ScratchMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- The finite loop decision is true exactly when every byte in the requested suffix agrees. -/
theorem eq_token_compare_iff (m : Memory) (offset scratch i remaining : Nat) :
    eqTokenCompare m offset scratch i remaining = true ↔
      ∀ j, j < remaining → memoryView m.data (offset+(i+j)) = memoryView m.data (scratch+(i+j)) := by
  induction remaining generalizing i with
  | zero => simp [eqTokenCompare]
  | succ remaining ih =>
    simp only [eqTokenCompare,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨first,rest⟩ j bound
      cases j with
      | zero => simpa only [Nat.add_zero] using first
      | succ j => simpa only [Nat.add_assoc,Nat.add_comm 1 j] using rest j (by omega)
    · intro all
      refine ⟨by simpa only [Nat.add_zero] using all 0 (by omega),?_⟩
      intro j bound
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using all (j+1) (by omega)

/-- For equally long represented spellings, native byte comparison is exactly list equality. -/
theorem eq_token_compare_spelling (m : Memory) (offset scratch : Nat) (name token : List X86.Byte)
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (lengths : name.length = token.length) :
    eqTokenCompare m offset scratch 0 token.length = decide (name=token) := by
  have iffMatch : eqTokenCompare m offset scratch 0 token.length = true ↔ name=token := by
    rw [eq_token_compare_iff]
    constructor
    · intro all
      apply List.ext_getElem lengths
      intro i nameBound tokenBound
      have a := nameStored.bytes i name[i] (by simp [nameBound])
      have b := tokenStored.bytes i token[i] (by simp [tokenBound])
      have same := all i tokenBound
      simpa only [Nat.zero_add,a,b] using same
    · intro equal i bound
      have nameBound : i < name.length := by omega
      have a := nameStored.bytes i name[i] (by simp [nameBound])
      have b := tokenStored.bytes i token[i] (by simp [bound])
      simpa only [Nat.zero_add,a,b,equal]
  cases result : eqTokenCompare m offset scratch 0 token.length <;> simp_all

/-- Original native call27 implements equality of equally long represented symbol spellings.
This is the name-comparison building block, not intern's ordered search or the complete reader. -/
theorem eq_token_refines (s : StoreRecord) (caller : Frame) (m : Memory) (inst : Instance)
    (offset scratch : Nat) (name token : List X86.Byte) (functionAddress globalAddress : Nat) (global : Global)
    (instanceEq : caller.inst = inst)
    (functionBinding : inst.funcs[27]? = some functionAddress)
    (functionFound : s.funcs[functionAddress]? = some
      (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body))
    (globalBinding : inst.globs[9]? = some globalAddress) (globalFound : s.globals[globalAddress]? = some global)
    (globalValue : global.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (lengths : name.length = token.length) (atom : offset+token.length < 32768)
    (tokenFits : scratch+token.length < 4294967296) (nameRoom : offset+token.length+1 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 token.length),.basic (.call 27)])
      (s,caller,[const32 (wasmBool (decide (name=token)))]) := by
  have run := eq_token_correct s caller m inst offset scratch token.length functionAddress globalAddress global
    instanceEq functionBinding functionFound globalBinding globalFound globalValue memoryBinding memoryFound
    (by omega) tokenFits nameRoom tokenStored.capacity
  have nul : memoryView m.data (offset+token.length)=0 := by rw [←lengths]; exact nameStored.nul
  simpa only [eqTokenResult,atom,nul,ite_true,eq_token_compare_spelling m offset scratch name token nameStored tokenStored lengths] using run

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_compare_iff

#print axioms SectorLisp.WasmBridge.eq_token_compare_spelling

#print axioms SectorLisp.WasmBridge.eq_token_refines
