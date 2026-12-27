import SectorLispWasm.RepairedRawHeapFrame

namespace SectorLisp.WasmBridge
open RepairedReader RawGcBoundary

/-- Exact entry-prefix preservation for every raw named Evlis call,
    derived from all18 source rules with both original GC orders. -/
theorem raw_record_named_evlis_old_agree {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvlisCost metadata st arguments environment out result events cost before after) :
    OldAgree st.data.heap out.data.heap st.data.next := by
  refine RawRecordNamedEvlisCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- Exact entry-prefix preservation for every raw named Evcon call,
    derived from all18 source rules with both original GC orders. -/
theorem raw_record_named_evcon_old_agree {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvconCost metadata st clauses environment out result events cost before after) :
    OldAgree st.data.heap out.data.heap st.data.next := by
  refine RawRecordNamedEvconCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- Exact entry-prefix preservation for every raw named Apply call,
    derived from all18 source rules with both original GC orders. -/
theorem raw_record_named_apply_old_agree {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after) :
    OldAgree st.data.heap out.data.heap st.data.next := by
  refine RawRecordNamedApplyCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- A caller's already established prefix closure is retained through exact
    source frames. This transports a discharged duty, and does not infer closure
    from a raw decoder or from prefix agreement alone. -/
theorem raw_old_closed_transport {src out : Heap} {mark : Nat}
    (closed : OldClosed src mark) (frame : OldAgree src out mark) : OldClosed out mark := by
  intro address p q old found
  exact closed address p q old ((frame address old).symm.trans found)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_record_named_evlis_old_agree
#print axioms SectorLisp.WasmBridge.raw_record_named_evcon_old_agree
#print axioms SectorLisp.WasmBridge.raw_record_named_apply_old_agree
#print axioms SectorLisp.WasmBridge.raw_old_closed_transport
