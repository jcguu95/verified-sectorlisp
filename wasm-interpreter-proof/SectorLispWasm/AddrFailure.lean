import SectorLispWasm.AddrAtom
import SectorLispWasm.AbortCore

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Actual atom p+3 guard rejects at the boundary before any field load. The
whole store and frame are retained, with exact code5/raw-pointer detail. -/
theorem addr_atom_guard_failure_abort (s : StoreRecord) (f : Frame) (p : I32)
    (requireAddress abortAddress : Nat) (saved : f.locs[0]?=some (.int32 p))
    (atom : p.toNat<32768) (outside : 32768≤p.toNat+3)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList addrAtomGuard) 5 p := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let rest : List AdministrativeInstruction := [const32 5,.basic (.getLocal 0),.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList addrAtomGuard)
      (s,f,[const32 p,const32 3,add,const32 32768,cmp] ++ rest) :=
    reduce_append (Reduce.getLocal saved) ([const32 3,add,const32 32768,cmp] ++ rest)
  have increment : ReduceTuple (s,f,[const32 p,const32 3,add,const32 32768,cmp] ++ rest)
      (s,f,[const32 (p+3),const32 32768,cmp] ++ rest) :=
    reduce_append (add_step s f p 3) ([const32 32768,cmp] ++ rest : List AdministrativeInstruction)
  have actual : (p+3).toNat = p.toNat+3 := by
    rw [BitVec.toNat_add]
    change (p.toNat+3)%4294967296 = p.toNat+3
    exact Nat.mod_eq_of_lt (by omega)
  have comparison : appRelop (.i (.lt .u)) (.int32 (p+3)) (.int32 32768) = false := by
    change decide ((p+3).toNat < 32768) = false
    simp only [actual,show ¬p.toNat+3<32768 by omega,decide_false]
  have compare : ReduceTuple (s,f,[const32 (p+3),const32 32768,cmp] ++ rest)
      (s,f,[const32 0] ++ rest) := by
    have step : Reduce s f [const32 (p+3),const32 32768,cmp]
        s f [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 (p+3)) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 (p+3)) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  have detail : ReduceTuple (s,f,[const32 0] ++ rest)
      (s,f,[const32 0,const32 5,const32 p,.basic (.call 5)]) :=
    reduce_context (Reduce.getLocal saved) [const32 0,const32 5] [.basic (.call 5)] rfl
  have args := (.tail (.tail (.tail (.tail .refl read) increment) compare) detail :
    ReduceTrans (s,f,toEList addrAtomGuard) (s,f,[const32 0,const32 5,const32 p,.basic (.call 5)]))
  obtain ⟨out,hole,path,pending⟩ := require_zero_abort_path s f f.inst 5 p
    requireAddress abortAddress requireBinding requireClosure abortBinding abortClosure
  exact ⟨out,hole,args.trans path,pending⟩

private theorem abort_void_block {s : StoreRecord} {f : Frame} {body : Wasm.Expr}
    {reason detail : I32} (abort : AbortPath s f (toEList body) reason detail) :
    AbortPath s f [.basic (.block (.result none) body)] reason detail := by
  obtain ⟨out,hole,path,pending⟩ := abort
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have before : ReduceTrans (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) := .tail .refl enter
  refine ⟨[.label 0 [] out],.label [] 0 [] hole [],
    before.trans (reduceTrans_label_context path 0),?_⟩
  have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail]] := (of_to_val _ _ pending).symm
  rw [source]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail]
    (.label [] 0 [] hole []))

/-- Complete addr9 body selects the atom branch and rejects before either
load16/decoder8 call or the cell branch. No memory or field validity premise. -/
theorem addr_atom_body_failure_abort (s : StoreRecord) (f : Frame) (p : I32)
    (requireAddress abortAddress : Nat) (saved : f.locs[0]?=some (.int32 p))
    (atom : p.toNat<32768) (outside : 32768≤p.toNat+3)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList FieldBody.addr) 5 p := by
  have guard := addr_atom_guard_failure_abort s f p requireAddress abortAddress saved atom outside
    requireBinding requireClosure abortBinding abortClosure
  have branch : AbortPath s f (toEList FieldBody.addrAtom) 5 p := by
    simpa only [addr_atom_exact,toEList,List.map_append] using guard.append (toEList addrAtomFields)
  have failed := (abort_void_block branch).append (toEList FieldBody.addrCell)
  have selected := addr_atom_check s f p saved atom
  have before := reduceTrans_append selected (toEList FieldBody.addrCell)
  obtain ⟨out,hole,path,pending⟩ := failed
  refine ⟨out,hole,?_,pending⟩
  rw [FieldBody.addr,toEList,List.map_append]
  exact before.trans path

/-- Full actual native addr9 call rejects the atomic boundary word, preserving
caller/store/world and proving every later normal continuation is empty. -/
theorem addr_atom_call_failure_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (p : I32) (address requireAddress abortAddress : Nat)
    (atom : p.toNat<32768) (outside : 32768≤p.toNat+3)
    (binding : caller.inst.funcs[9]?=some address)
    (closure : s.funcs[address]?=some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.addr))
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,[const32 p,.basic (.call 9)],world⟩
      ⟨s,caller,out,world⟩ ∧ ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  have body := addr_atom_body_failure_abort s ⟨[.int32 p]++nZeros [.i32],inst⟩ p
    requireAddress abortAddress rfl atom outside requireBinding requireClosure abortBinding abortClosure
  have path := call_native_abort_path s caller inst 9 address [.i32] [.i32] [.i32] FieldBody.addr
    [.int32 p] 5 p binding closure rfl body
  exact path.browser_terminal b world

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.addr_atom_guard_failure_abort
#print axioms SectorLisp.WasmBridge.addr_atom_body_failure_abort
#print axioms SectorLisp.WasmBridge.addr_atom_call_failure_terminal
