import SectorLispWasm.RepairedRawEvalAtomWidth

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Expose all18 source width preservation at the Evlis entry. Initial name,
heap/field/environment widths and the final finite name bound remain explicit.
The existing mixed-order source and exact READ/PRINT behavior are retained;
no machine run or source certificate is assumed. -/
theorem raw_record_evlis_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment value : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvlisCost metadata st arguments environment out value events cost before after) :
    RecordWidthDuty st out environment value before after := by
  refine RawRecordNamedEvlisCost.rec
    (motive_1:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_2:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_3:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_4:=fun st _ _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro lookupCost st symbol environment result names nonzero lookup offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,assoc_atom_width (assoc_cost_erases lookup) heap⟩
  · intro st address arguments environment value rest names expressionFields valueFields offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields valueFields).1⟩
  · intro childCost st out address clauses environment result events before after expressionFields child ih
    exact ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heapOut next root before middle after fetched notQuote notCond first second gc ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_apply_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    obtain ⟨collected,rootWidth⟩:=mixed_gc_atom_widths (heap_collect_cost_erases gc) tail.heap tail.result
    exact ⟨tail.offsets,collected,tail.fields,rootWidth⟩
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      nonempty fetched first second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evlis_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    exact ⟨tail.offsets,heap_atom_widths_write tail.heap head.result tail.result,tail.fields,True.intro⟩
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_eval_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      clausesFields clauseFields first currentFields second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evcon_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding currentFields bodyFields
      child ih offsets heap fields envWidth limit
    obtain ⟨boundHeap,boundWidth⟩:=pairlis_atom_widths (pairlis_cost_erases binding) heap envWidth
    exact ih offsets boundHeap fields boundWidth limit
  · intro childCost lookupCost st out symbol arguments environment function result events before after dispatch lookup child ih
    exact ih
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    simp only [AssemblyLisp.eqResult]
    split <;> change _<32768 <;> decide
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap_atom_widths_write heap (fetch_atom_widths heap fields first).1
      (fetch_atom_widths heap fields second).1,fields,True.intro⟩
  · intro st symbol arguments environment p rest names dispatch first offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    cases p <;> change _<32768 <;> decide
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).1⟩
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).2⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_read_atom_widths primitive offsets heap limit
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_print_atom_widths primitive offsets heap fields
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩


/-- Expose all18 source width preservation at the Evcon entry. Initial name,
heap/field/environment widths and the final finite name bound remain explicit.
The existing mixed-order source and exact READ/PRINT behavior are retained;
no machine run or source certificate is assumed. -/
theorem raw_record_evcon_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment value : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvconCost metadata st clauses environment out value events cost before after) :
    RecordWidthDuty st out environment value before after := by
  refine RawRecordNamedEvconCost.rec
    (motive_1:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_2:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_3:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_4:=fun st _ _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro lookupCost st symbol environment result names nonzero lookup offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,assoc_atom_width (assoc_cost_erases lookup) heap⟩
  · intro st address arguments environment value rest names expressionFields valueFields offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields valueFields).1⟩
  · intro childCost st out address clauses environment result events before after expressionFields child ih
    exact ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heapOut next root before middle after fetched notQuote notCond first second gc ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_apply_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    obtain ⟨collected,rootWidth⟩:=mixed_gc_atom_widths (heap_collect_cost_erases gc) tail.heap tail.result
    exact ⟨tail.offsets,collected,tail.fields,rootWidth⟩
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      nonempty fetched first second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evlis_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    exact ⟨tail.offsets,heap_atom_widths_write tail.heap head.result tail.result,tail.fields,True.intro⟩
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_eval_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      clausesFields clauseFields first currentFields second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evcon_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding currentFields bodyFields
      child ih offsets heap fields envWidth limit
    obtain ⟨boundHeap,boundWidth⟩:=pairlis_atom_widths (pairlis_cost_erases binding) heap envWidth
    exact ih offsets boundHeap fields boundWidth limit
  · intro childCost lookupCost st out symbol arguments environment function result events before after dispatch lookup child ih
    exact ih
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    simp only [AssemblyLisp.eqResult]
    split <;> change _<32768 <;> decide
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap_atom_widths_write heap (fetch_atom_widths heap fields first).1
      (fetch_atom_widths heap fields second).1,fields,True.intro⟩
  · intro st symbol arguments environment p rest names dispatch first offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    cases p <;> change _<32768 <;> decide
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).1⟩
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).2⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_read_atom_widths primitive offsets heap limit
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_print_atom_widths primitive offsets heap fields
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩


/-- Expose all18 source width preservation at the Apply entry. Initial name,
heap/field/environment widths and the final finite name bound remain explicit.
The existing mixed-order source and exact READ/PRINT behavior are retained;
no machine run or source certificate is assumed. -/
theorem raw_record_apply_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment value : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedApplyCost metadata st function arguments environment out value events cost before after) :
    RecordWidthDuty st out environment value before after := by
  refine RawRecordNamedApplyCost.rec
    (motive_1:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_2:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_3:=fun st _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    (motive_4:=fun st _ _ environment out value _ _ before after _=>RecordWidthDuty st out environment value before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro lookupCost st symbol environment result names nonzero lookup offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,assoc_atom_width (assoc_cost_erases lookup) heap⟩
  · intro st address arguments environment value rest names expressionFields valueFields offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields valueFields).1⟩
  · intro childCost st out address clauses environment result events before after expressionFields child ih
    exact ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heapOut next root before middle after fetched notQuote notCond first second gc ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_apply_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    obtain ⟨collected,rootWidth⟩:=mixed_gc_atom_widths (heap_collect_cost_erases gc) tail.heap tail.result
    exact ⟨tail.offsets,collected,tail.fields,rootWidth⟩
  · intro st environment names offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,by change 0<32768;decide⟩
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      nonempty fetched first second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evlis_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    have tail:=ihSecond head.offsets head.heap head.fields envWidth limit
    exact ⟨tail.offsets,heap_atom_widths_write tail.heap head.result tail.result,tail.fields,True.intro⟩
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
      offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_eval_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      clausesFields clauseFields first currentFields second ihFirst ihSecond offsets heap fields envWidth limit
    obtain ⟨_,_,order⟩:=raw_record_named_evcon_cost_extension second
    have head:=ihFirst offsets heap fields envWidth (by omega)
    exact ihSecond head.offsets head.heap head.fields envWidth limit
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding currentFields bodyFields
      child ih offsets heap fields envWidth limit
    obtain ⟨boundHeap,boundWidth⟩:=pairlis_atom_widths (pairlis_cost_erases binding) heap envWidth
    exact ih offsets boundHeap fields boundWidth limit
  · intro childCost lookupCost st out symbol arguments environment function result events before after dispatch lookup child ih
    exact ih
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    simp only [AssemblyLisp.eqResult]
    split <;> change _<32768 <;> decide
  · intro st symbol arguments environment p tail q rest names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap_atom_widths_write heap (fetch_atom_widths heap fields first).1
      (fetch_atom_widths heap fields second).1,fields,True.intro⟩
  · intro st symbol arguments environment p rest names dispatch first offsets heap fields envWidth limit
    refine ⟨offsets,heap,fields,?_⟩
    cases p <;> change _<32768 <;> decide
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).1⟩
  · intro st symbol arguments environment p rest x y names dispatch first second offsets heap fields envWidth limit
    exact ⟨offsets,heap,fields,(fetch_atom_widths heap fields second).2⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_read_atom_widths primitive offsets heap limit
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
      offsets heap fields envWidth limit
    obtain ⟨names,heapWidths,resultWidth,fieldWidths⟩:=raw_record_named_print_atom_widths primitive offsets heap fields
    exact ⟨names,heapWidths,fieldWidths,resultWidth⟩


end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_evlis_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_evcon_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_apply_atom_widths
