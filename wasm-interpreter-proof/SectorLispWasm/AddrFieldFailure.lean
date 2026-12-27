import SectorLispWasm.AddrFailureBindings

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- A pending abort is retained under the actual empty-result block. -/
private theorem abort_void_block {s : StoreRecord} {f : Frame} {body : Wasm.Expr}
    {reason detail : I32} (abort : AbortPath s f (toEList body) reason detail) :
    AbortPath s f [.basic (.block (.result none) body)] reason detail := by
  obtain ⟨out,hole,path,pending⟩ := abort
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have before : ReduceTrans (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) := .tail .refl enter
  refine ⟨[.label 0 [] out],.label [] 0 [] hole [],before.trans (reduceTrans_label_context path 0),?_⟩
  have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail]] := (of_to_val _ _ pending).symm
  rw [source]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
    [.int32 reason,.int32 detail] (.label [] 0 [] hole []))

/-- Execute the real local read and load16_u before native decoder8 abort.
The loaded halfword itself is the exact code6 detail. -/
theorem addr_atomic_field_failure (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame)
    (m : Memory) (p : I32) (off : Nat) (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 p)) (binding : f.inst.memory[0]?=some 0)
    (memory : s.mems[0]?=some m) (capacity : p.toNat+off+2≤lengthMem m)
    (notAtom : 32768≤(halfAt m (p.toNat+off)).toNat)
    (unaligned : halfAt m (p.toNat+off) &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
    AbortPath s f (toEList [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,off⟩,.call 8,.drop])
      6 (halfAt m (p.toNat+off)) := by
  have load := reduceTrans_append (local_half_load s f m p off 0 saved binding memory capacity)
    [.basic (.call 8),.basic .drop]
  obtain ⟨out,hole,path,pending⟩ := (decode_call_failure env s f (halfAt m (p.toNat+off))
    instEq funcs notAtom unaligned).append [.basic .drop]
  refine ⟨out,hole,?_,pending⟩
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    using load.trans path

private theorem after_atom_guard (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame) (p detail : I32)
    (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 p)) (room : p.toNat+3<32768)
    (fields : AbortPath s f (toEList addrAtomFields) 6 detail) :
    AbortPath s f (toEList FieldBody.addrAtom) 6 detail := by
  have guard := reduceTrans_append (addr_atom_guard env.toAddrRuntime s f p instEq funcs saved room)
    (toEList addrAtomFields)
  obtain ⟨out,hole,path,pending⟩ := fields
  refine ⟨out,hole,?_,pending⟩
  simpa only [ReduceTrans,ReduceTuple,addr_atom_exact,toEList,List.map_append,List.nil_append] using guard.trans path

private theorem atom_body_context (s : StoreRecord) (f : Frame) (p detail : I32)
    (saved : f.locs[0]?=some (.int32 p)) (atom : p.toNat<32768)
    (branch : AbortPath s f (toEList FieldBody.addrAtom) 6 detail) :
    AbortPath s f (toEList FieldBody.addr) 6 detail := by
  have failed := (abort_void_block branch).append (toEList FieldBody.addrCell)
  have before := reduceTrans_append (addr_atom_check s f p saved atom) (toEList FieldBody.addrCell)
  obtain ⟨out,hole,path,pending⟩ := failed
  refine ⟨out,hole,?_,pending⟩
  rw [FieldBody.addr,toEList,List.map_append]
  exact before.trans path

/-- Complete addr9 body fails on its first actual atomic field. The second field,
early return and cell branch remain suspended; no heap/store change occurs. -/
theorem addr_first_field_body_failure (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame)
    (m : Memory) (p : I32) (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 p)) (room : p.toNat+3<32768)
    (binding : f.inst.memory[0]?=some 0) (memory : s.mems[0]?=some m)
    (capacity : p.toNat+2≤lengthMem m)
    (notAtom : 32768≤(halfAt m p.toNat).toNat)
    (unaligned : halfAt m p.toNat &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
    AbortPath s f (toEList FieldBody.addr) 6 (halfAt m p.toNat) := by
  have first := addr_atomic_field_failure env s f m p 0 instEq funcs saved binding memory
    (by simpa using capacity) (by simpa using notAtom) (by simpa using unaligned)
  have fields : AbortPath s f (toEList addrAtomFields) 6 (halfAt m p.toNat) := by
    simpa only [ReduceTrans,ReduceTuple,addrAtomFields,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,Nat.add_zero]
      using first.append (toEList [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩,.call 8,.drop,.getLocal 0,.return_])
  exact atom_body_context s f p (halfAt m p.toNat) saved (by omega)
    (after_atom_guard env s f p (halfAt m p.toNat) instEq funcs saved room fields)

/-- Complete addr9 body successfully validates the first field, then its second
actual load/decoder aborts. This also governs CAR, which cannot skip that check. -/
theorem addr_second_field_body_failure (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame)
    (m : Memory) (p : I32) (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 p)) (room : p.toNat+3<32768)
    (binding : f.inst.memory[0]?=some 0) (memory : s.mems[0]?=some m)
    (capacity : p.toNat+4≤lengthMem m)
    (validHead : (halfAt m p.toNat).toNat<32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0)
    (notAtom : 32768≤(halfAt m (p.toNat+2)).toNat)
    (unaligned : halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
    AbortPath s f (toEList FieldBody.addr) 6 (halfAt m (p.toNat+2)) := by
  have head := addr_atomic_field env.toAddrRuntime s f m p 0 instEq funcs saved binding memory
    (by omega) (by simpa using validHead)
  have tail := (addr_atomic_field_failure env s f m p 2 instEq funcs saved binding memory
    (by omega) notAtom unaligned).append (toEList [.getLocal 0,.return_])
  have before := reduceTrans_append head
    (toEList [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩,.call 8,.drop,.getLocal 0,.return_])
  obtain ⟨out,hole,path,pending⟩ := tail
  have fields : AbortPath s f (toEList addrAtomFields) 6 (halfAt m (p.toNat+2)) := by
    refine ⟨out,hole,?_,pending⟩
    simpa only [ReduceTrans,ReduceTuple,addrAtomFields,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
      using before.trans path
  exact atom_body_context s f p (halfAt m (p.toNat+2)) saved (by omega)
    (after_atom_guard env s f p (halfAt m (p.toNat+2)) instEq funcs saved room fields)

/-- The complete non-atom addr9 body rejects the unaligned input through decoder8,
before computing an index, reading heap count or loading any cell field. -/
theorem addr_unaligned_body_failure (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame) (p : I32)
    (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs) (saved : f.locs[0]?=some (.int32 p))
    (notAtom : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
    AbortPath s f (toEList FieldBody.addr) 6 p := by
  have check := reduceTrans_append (addr_cell_check s f p saved notAtom) (toEList FieldBody.addrCell)
  have get : ReduceTuple (s,f,toEList [.getLocal 0,.call 8,.drop])
      (s,f,[const32 p,.basic (.call 8),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 8),.basic .drop]
  have before := reduceTrans_append (.tail .refl get : ReduceTrans
    (s,f,toEList [.getLocal 0,.call 8,.drop]) (s,f,[const32 p,.basic (.call 8),.basic .drop]))
    (toEList (addrIndex++addrBound++addrResult))
  obtain ⟨out,hole,path,pending⟩ := (decode_call_failure env s f p instEq funcs notAtom unaligned).append
    ([.basic .drop]++toEList (addrIndex++addrBound++addrResult))
  refine ⟨out,hole,?_,pending⟩
  simpa only [ReduceTrans,ReduceTuple,FieldBody.addr,addr_cell_exact,toEList,List.map_append,List.nil_append,List.append_assoc,
    List.cons_append] using check.trans (before.trans path)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.addr_atomic_field_failure
#print axioms SectorLisp.WasmBridge.addr_first_field_body_failure
#print axioms SectorLisp.WasmBridge.addr_second_field_body_failure
#print axioms SectorLisp.WasmBridge.addr_unaligned_body_failure
