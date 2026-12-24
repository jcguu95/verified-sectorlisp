import SectorLispWasm.ScanPrefix

namespace SectorLisp.WasmBridge
open Wasm

/-- The current browser queue suffix is the original source scanner's remaining keys. -/
def ScanInput (w : HostWorld) (keys : List X86.BiosKey) : Prop :=
  w.keys.drop w.position=keys.map (fun key=>extendedByte key.ascii)

theorem ScanInput.head {w : HostWorld} {key : X86.BiosKey} {rest : List X86.BiosKey}
    (input : ScanInput w (key::rest)) : w.keys[w.position]?=some (extendedByte key.ascii) := by
  have head:=congrArg (fun l:List I32=>l[0]?) input
  simpa only [List.getElem?_drop,Nat.add_zero,List.map_cons,List.getElem?_cons_zero] using head

theorem ScanInput.afterKey {w : HostWorld} {key : X86.BiosKey} {rest : List X86.BiosKey}
    (input : ScanInput w (key::rest)) : ScanInput (readKeyWorld w (extendedByte key.ascii)) rest := by
  change w.keys.drop (w.position+1)=rest.map (fun k=>extendedByte k.ascii)
  rw [List.drop_add_one_eq_tail_drop,input]
  rfl

theorem ScanInput.hit {w : HostWorld} {keys : List X86.BiosKey} (input : ScanInput w keys) (rule : I32) :
    ScanInput (hitWorld w rule) keys := input

/-- Exact source-consumption effects give the final browser queue suffix. -/
theorem ScanInput.afterEffects {w v : HostWorld} {keys : List X86.BiosKey} {consumed : Nat}
    (input : ScanInput w keys) (effects : ScanEffects w v (keys.take consumed)) (bound : consumed≤keys.length) :
    ScanInput v (keys.drop consumed) := by
  unfold ScanInput
  rw [effects.keys,effects.position,List.length_take,Nat.min_eq_left bound,←List.drop_drop,input,←List.map_drop]

/-- Source append grows by at most one byte, so the same global scratch budget serves the child. -/
theorem scan_append_length_bound (pending : X86.Byte) (token : List X86.Byte) :
    (X86.appendTokenByte pending token).length≤token.length+1 := by
  unfold X86.appendTokenByte
  split <;> simp_all

theorem scan_steps_succ (steps : I32) (cost : Nat) :
    steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (cost+1) := by
  change steps+BitVec.ofNat 32 1+BitVec.ofNat 32 cost=_
  rw [BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_comm 1 cost]

/-- A nonempty source token with the scratch budget is a nonzero actual i32 length. -/
theorem scan_token_length_nonzero (bounds : ScanBounds) (token : List X86.Byte)
    (positive : 0<token.length) (fits : token.length≤bounds.maxToken) : BitVec.ofNat 32 token.length≠0 := by
  intro zero
  have equal:=congrArg BitVec.toNat zero
  simp only [BitVec.toNat_ofNat] at equal
  change token.length%4294967296=0 at equal
  have h:=bounds.addressBound
  omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanInput.head
#print axioms SectorLisp.WasmBridge.ScanInput.afterKey
#print axioms SectorLisp.WasmBridge.ScanInput.hit
#print axioms SectorLisp.WasmBridge.ScanInput.afterEffects
#print axioms SectorLisp.WasmBridge.scan_append_length_bound
#print axioms SectorLisp.WasmBridge.scan_steps_succ
#print axioms SectorLisp.WasmBridge.scan_token_length_nonzero
