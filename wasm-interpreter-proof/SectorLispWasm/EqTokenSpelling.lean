import SectorLispWasm.EqTokenRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Names and tokens contain no embedded NUL; termination is represented separately. -/
def NoNul (bytes : List X86.Byte) : Prop := ∀ i (bound : i < bytes.length), bytes[i]'bound ≠ 0

/-- The native result agrees with spelling equality for every pair of lengths.
Short names fail at their terminating NUL; long names fail the requested-length NUL test. -/
theorem eq_token_spelling (m : Memory) (offset scratch : Nat) (name token : List X86.Byte)
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (nameNonzero : NoNul name) (tokenNonzero : NoNul token)
    (nameAtom : offset+name.length < 32768) :
    eqTokenResult m offset scratch token.length = decide (name=token) := by
  by_cases lengths : name.length = token.length
  · have atom : offset+token.length < 32768 := by omega
    have nul : memoryView m.data (offset+token.length)=0 := by rw [←lengths]; exact nameStored.nul
    simpa only [eqTokenResult,atom,nul,ite_true] using
      eq_token_compare_spelling m offset scratch name token nameStored tokenStored lengths
  · have unequal : name ≠ token := by intro h; exact lengths (congrArg List.length h)
    by_cases atom : offset+token.length < 32768
    · by_cases short : name.length < token.length
      · have noMatch : eqTokenCompare m offset scratch 0 token.length = false := by
          have notTrue : eqTokenCompare m offset scratch 0 token.length ≠ true := by
            intro yes
            have all := (eq_token_compare_iff m offset scratch 0 token.length).mp yes
            have atNul := all name.length short
            have tokenByte := tokenStored.bytes name.length token[name.length] (by simp [short])
            have nonzero := tokenNonzero name.length short
            have contradiction : (0 : X86.Byte)=token[name.length] := by
              simpa only [Nat.zero_add,nameStored.nul,tokenByte] using atNul
            exact nonzero contradiction.symm
          cases result : eqTokenCompare m offset scratch 0 token.length
          · rfl
          · exact False.elim (notTrue result)
        simp only [eqTokenResult,atom,ite_true,noMatch,ite_self,unequal,decide_false]
      · have long : token.length < name.length := by omega
        have byte := nameStored.bytes token.length name[token.length] (by simp [long])
        have nonzero : memoryView m.data (offset+token.length) ≠ 0 := by
          rw [byte]; exact nameNonzero token.length long
        simp only [eqTokenResult,atom,ite_true,nonzero,ite_false,unequal,decide_false]
    · simp only [eqTokenResult,atom,ite_false,unequal,decide_false]

/-- Complete actual call27 refines arbitrary-length symbol spelling equality.
The one-page atom region bounds every guard/load address, even for unequal lengths. -/
theorem eq_token_spelling_refines (s : StoreRecord) (caller : Frame) (m : Memory) (inst : Instance)
    (offset scratch : Nat) (name token : List X86.Byte) (functionAddress globalAddress : Nat) (global : Global)
    (instanceEq : caller.inst = inst)
    (functionBinding : inst.funcs[27]? = some functionAddress)
    (functionFound : s.funcs[functionAddress]? = some
      (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body))
    (globalBinding : inst.globs[9]? = some globalAddress) (globalFound : s.globals[globalAddress]? = some global)
    (globalValue : global.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (nameNonzero : NoNul name) (tokenNonzero : NoNul token)
    (nameAtom : offset+name.length < 32768) (tokenBound : token.length < 32768)
    (tokenFits : scratch+token.length < 4294967296) (atomMemory : 65536 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 token.length),.basic (.call 27)])
      (s,caller,[const32 (wasmBool (decide (name=token)))]) := by
  have run := eq_token_correct s caller m inst offset scratch token.length functionAddress globalAddress global
    instanceEq functionBinding functionFound globalBinding globalFound globalValue memoryBinding memoryFound
    (by omega) tokenFits (by omega) tokenStored.capacity
  rw [eq_token_spelling m offset scratch name token nameStored tokenStored nameNonzero tokenNonzero nameAtom] at run
  exact run

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_spelling

#print axioms SectorLisp.WasmBridge.eq_token_spelling_refines
