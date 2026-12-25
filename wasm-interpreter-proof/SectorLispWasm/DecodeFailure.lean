import SectorLispWasm.AbortCore
import SectorLispWasm.DecodeGuard

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Raw non-atom words with nonzero low alignment bits fail the exact native
pointer condition. Neither invalid words nor failure are coerced to NIL. -/
theorem pointer_condition_zero (p : I32) (large : 32768≤p.toNat)
    (unaligned : p &&& BitVec.ofNat 32 3≠BitVec.ofNat 32 0) : pointerCondition p=0 := by
  have test : Int.ieqz (p &&& BitVec.ofNat 32 3)=false := by
    have flip := Ne.symm unaligned
    simp [Int.ieqz,Int.ieq,Int.zero,flip]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 (BitVec.ofNat 32 32768))=false := by
    change decide (p.toNat<32768)=false
    simp [show ¬p.toNat<32768 by omega]
  simp [pointerCondition,test,comparison,wasmBool]

/-- The entire decoded decoder body rejects an invalid raw pointer and reaches
abort4 with code6 and that exact raw word as detail. Store/caller are retained. -/
theorem decode_invalid_body_abort (s : StoreRecord) (f : Frame) (p : I32)
    (requireAddress abortAddress : Nat) (saved : f.locs[0]?=some (.int32 p))
    (large : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3≠BitVec.ofNat 32 0)
    (binding : f.inst.funcs[5]?=some requireAddress)
    (closure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList FieldBody.decode) 6 p := by
  have args := decode_arguments s f p saved
  rw [pointer_condition_zero p large unaligned] at args
  obtain ⟨out,hole,path,pending⟩ := (require_zero_abort_path s f f.inst 6 p requireAddress abortAddress
    binding closure abortBinding abortClosure).append [.basic (.getLocal 0)]
  exact ⟨out,hole,args.trans path,pending⟩

/-- Complete actual decoder8 call with an invalid raw pointer is terminal at
abort4. Its final store, caller and host world are exactly the initial ones. -/
theorem decode_invalid_call_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (p : I32) (decodeAddress requireAddress abortAddress : Nat)
    (large : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3≠BitVec.ofNat 32 0)
    (decodeBinding : caller.inst.funcs[8]?=some decodeAddress)
    (decodeClosure : s.funcs[decodeAddress]?=some (.funcNative inst (.tf [.i32] [.i32]) [] FieldBody.decode))
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,[const32 p,.basic (.call 8)],world⟩ ⟨s,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  have body := decode_invalid_body_abort s ⟨[.int32 p],inst⟩ p requireAddress abortAddress rfl
    large unaligned requireBinding requireClosure abortBinding abortClosure
  have path := call_native_abort_path s caller inst 8 decodeAddress [.i32] [.i32] [] FieldBody.decode
    [.int32 p] 6 p decodeBinding decodeClosure rfl body
  exact path.browser_terminal b world

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.pointer_condition_zero
#print axioms SectorLisp.WasmBridge.decode_invalid_body_abort
#print axioms SectorLisp.WasmBridge.decode_invalid_call_terminal
