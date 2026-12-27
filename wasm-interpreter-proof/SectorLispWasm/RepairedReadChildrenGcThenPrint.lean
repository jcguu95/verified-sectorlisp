import SectorLispWasm.RepairedRawGcThenPrint
import SectorLispWasm.RepairedOriginalReadBoundary

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Original finite PRINT is independent of the atomic-field view. Every
    chosen alias, raw return register, cost, ordered event and final state is
    retained; no metadata-stability or defined-field inclusion duty is needed. -/
theorem print_cost_field_lift {names : SourceNames}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out result events cost) :
    PrintBuiltinCost browserPrintContext names.spelling (FieldLift.state names st)
      arguments first environment (FieldLift.state names out) result events cost := by
  obtain ⟨registers,requests,execution,returned,live,rfl,eventEq⟩:=source
  exact ⟨registers,requests,FieldLift.print_arguments_cost execution _,returned,live,rfl,eventEq⟩

/-- Original READ and all18 raw source children derive the collection
    order and old-prefix closure, then construct native16/drop/Apply19 PRINT.
    Every original mixed-GC outcome and chosen PRINT alias is retained. Only
    GC-entry runtime/resources, old environment and the selected atomic fetch
    remain explicit; no target run, result-fit or global heap window is given. -/
theorem raw_read_application_collect_then_print
    {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 gcState : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data)
    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {before middle after : SourceNames}
    (head : RawRecordNamedEvlisCost metadata st sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost before middle)
    (sourceTail : RawRecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    {fuel gcCost printCost sourceFuel : Nat} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds gcState [] (gcCost+printCost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap st.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some result)
    (costEq : gcCost=1+3*(result.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : result.next≤ceiling.heap)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect st.data.next gcState.data.heap gcState.data.next resultPtr leftHeap leftNext leftRoot)
    {arguments first tail environment aliasPointer : Ptr} {printed : AssemblyLisp.EvalState}
    {events : List X86.BiosEvent}
    (found : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) arguments=some (first,tail))
    (firstAtomic : FetchAtomicOutside st.data.next leftNext arguments first tail)
    (oldEnvironment : OldPtr st.data.next environment)
    (printSource : PrintBuiltinCost browserPrintContext after.spelling
      (AssemblyLisp.collect gcState leftHeap leftNext) arguments first environment printed aliasPointer events printCost)
    (outputRoom : w.output.length+events.length≤262144) (eventRoom : w.events.length+events.length≤524288)
    (b : HostBindings) (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env printer)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap st.data.next gcState.data.next (result.next-gcState.data.next)
    let next := st.data.next+(result.next-gcState.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=st.data.next+shape.cells ∧ next=st.data.next+shape.cells ∧
      LaidOut st.data.next leftHeap st.data.next leftRoot leftPlan ∧
      LaidOut st.data.next heap st.data.next (mapPtr (C.renumber st.data.next gcState.data.next) result.root) rightPlan ∧
      ∃ targetPrinted collectActions s' m' w' printActions s'' w'' sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber st.data.next gcState.data.next) result.root))],w'⟩ ∧
        BrowserRun b printActions
          ⟨s',caller,RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
            (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w'⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)] ++
            [.basic .drop] ++ RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
              (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        RawRecordEvaluationState env bounds targetPrinted after ((fuel-gcCost)-(printCost+1))
          ((steps+BitVec.ofNat 32 gcCost)+BitVec.ofNat 32 (printCost+1)) pending hits s'' m' dynamic ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect gcState heap next)
          (mapPtr (relocate leftPlan rightPlan st.data.next) arguments) (mapPtr (relocate leftPlan rightPlan st.data.next) first)
          (mapPtr (relocate leftPlan rightPlan st.data.next) environment) targetPrinted aliasPointer events printCost ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect gcState heap next)
          (mapPtr (relocate leftPlan rightPlan st.data.next) arguments) (mapPtr (relocate leftPlan rightPlan st.data.next) first)
          (mapPtr (relocate leftPlan rightPlan st.data.next) environment) targetPrinted
          (decodePrintWord (X86.encodePtr aliasPointer)) events printCost ∧
        targetPrinted.world=printed.world ∧ targetPrinted.data.heap=heap ∧ targetPrinted.data.next=next ∧
        OldClosed heap next ∧ Encodable (decodePrintWord (X86.encodePtr aliasPointer)) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w w'' events := by
  have kept := Lisp.keeps_trans (raw_evlis_keeps head) (raw_apply_keeps sourceTail)
  have parentClosed : OldClosed st.data.heap st.data.next := by
    rw [dataEq]
    exact read_heap_closed read valid parsed.eval.data.next
  have closed : OldClosed gcState.data.heap st.data.next := by
    intro address p q old found
    have original : st.data.heap address=some (p,q) := (kept.2 address old).symm.trans found
    exact parentClosed address p q old original
  exact raw_collect_then_print_alias profile maximum inputs source costEq encoded kept.1 capacity closed
    left found firstAtomic oldEnvironment printSource outputRoom eventRoom
    b printer printerBindings address binding closure

/-- Every record-named application child supplies the actual selected raw
    fetch and its atomic duty from defined-field inclusion and atom-only fields.
    Original READ supplies prefix closure; native16/drop/Apply19 PRINT follows
    either original mixed-GC outcome with exact AX, full state and effects.
    Metadata stability, entry inclusion/atom-only fields and GC-entry runtime/
    resources remain explicit; full native22 recursion is not claimed. -/
theorem partial_children_collect_then_print
    {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 gcState : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data)
    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {before middle after : SourceNames}
    (stable : FieldLift.StableMetadata metadata)
    (included : PartialFieldLift.Included st before)
    (atoms : AtomFields st)
    (head : RecordNamedEvlisCost metadata st sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost before middle)
    (sourceTail : RecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    {fuel gcCost printCost sourceFuel : Nat} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds (FieldLift.state after gcState) [] (gcCost+printCost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap st.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some result)
    (costEq : gcCost=1+3*(result.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : result.next≤ceiling.heap)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect st.data.next gcState.data.heap gcState.data.next resultPtr leftHeap leftNext leftRoot)
    {arguments first tail environment aliasPointer : Ptr} {printed : AssemblyLisp.EvalState}
    {events : List X86.BiosEvent}
    (found : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) arguments=some (first,tail))
    (oldEnvironment : OldPtr st.data.next environment)
    (printSource : PrintBuiltinCost browserPrintContext after.spelling
      (AssemblyLisp.collect gcState leftHeap leftNext) arguments first environment printed aliasPointer events printCost)
    (outputRoom : w.output.length+events.length≤262144) (eventRoom : w.events.length+events.length≤524288)
    (b : HostBindings) (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env printer)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap st.data.next gcState.data.next (result.next-gcState.data.next)
    let next := st.data.next+(result.next-gcState.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=st.data.next+shape.cells ∧ next=st.data.next+shape.cells ∧
      LaidOut st.data.next leftHeap st.data.next leftRoot leftPlan ∧
      LaidOut st.data.next heap st.data.next (mapPtr (C.renumber st.data.next gcState.data.next) result.root) rightPlan ∧
      ∃ targetPrinted collectActions s' m' w' printActions s'' w'' sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber st.data.next gcState.data.next) result.root))],w'⟩ ∧
        BrowserRun b printActions
          ⟨s',caller,RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
            (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w'⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)] ++
            [.basic .drop] ++ RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
              (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        RawRecordEvaluationState env bounds targetPrinted after ((fuel-gcCost)-(printCost+1))
          ((steps+BitVec.ofNat 32 gcCost)+BitVec.ofNat 32 (printCost+1)) pending hits s'' m' dynamic ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect (FieldLift.state after gcState) heap next)
          (mapPtr (relocate leftPlan rightPlan st.data.next) arguments) (mapPtr (relocate leftPlan rightPlan st.data.next) first)
          (mapPtr (relocate leftPlan rightPlan st.data.next) environment) targetPrinted aliasPointer events printCost ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect (FieldLift.state after gcState) heap next)
          (mapPtr (relocate leftPlan rightPlan st.data.next) arguments) (mapPtr (relocate leftPlan rightPlan st.data.next) first)
          (mapPtr (relocate leftPlan rightPlan st.data.next) environment) targetPrinted
          (decodePrintWord (X86.encodePtr aliasPointer)) events printCost ∧
        targetPrinted.world=printed.world ∧ targetPrinted.data.heap=heap ∧ targetPrinted.data.next=next ∧
        OldClosed heap next ∧ Encodable (decodePrintWord (X86.encodePtr aliasPointer)) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w w'' events := by
  obtain ⟨middleIncluded,rawHead⟩:=PartialFieldLift.evlis stable head included
  obtain ⟨afterIncluded,rawTail⟩:=PartialFieldLift.apply stable sourceTail middleIncluded
  have afterAtoms:=apply_atoms sourceTail (evlis_atoms head atoms)
  obtain ⟨rawFound,firstOutside⟩:=partial_collected_fetch (mark:=st.data.next) afterIncluded afterAtoms found
  have liftedPrint:=print_cost_field_lift printSource
  exact raw_read_application_collect_then_print (st:=FieldLift.state before st)
    (st1:=FieldLift.state middle st1) (gcState:=FieldLift.state after gcState)
    read valid dataEq rawHead rawTail profile maximum inputs source costEq encoded capacity left
    rawFound firstOutside oldEnvironment liftedPrint outputRoom eventRoom
    b printer printerBindings address binding closure

/-- The same completed original native31 return supplies entry inclusion
    and atom-only fields for every record-named application child. Its original
    READ cost derives the erased READ relation and old-prefix closure; native16/
    drop/Apply19 PRINT follows with exact AX, full state and ordered effects.
    The intervening source children are lifted, not asserted to be machine runs;
    metadata stability and actual GC-entry/runtime/resources remain explicit. -/
theorem original_native_read_children_collect_then_print
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st1 gcState : AssemblyLisp.EvalState}
    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {middle after : SourceNames}
    (stable : FieldLift.StableMetadata metadata)
    (head : RecordNamedEvlisCost metadata parsed.eval sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost (SourceNames.ofReader parsed) middle)
    (sourceTail : RecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    (b : HostBindings)
    {fuel gcCost printCost sourceFuel : Nat} {result : CopyResult}
    {readCost readFuel : Nat} {readSteps readHits : I32}
    {readStore : StoreRecord} {readCaller : Frame} {readMemory : Memory} {readWorld : HostWorld}
    (readSource : ReadCost browserReaderContext (readRawState initial) parsed readResult readEvents readCost)
    (actualRead : RepairedReader.OriginalReadBoundary.Result env bounds b initial parsed readResult
      readEvents readCost readStore readCaller readMemory readWorld readFuel readSteps readHits)
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds (FieldLift.state after gcState) [] (gcCost+printCost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap parsed.eval.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some result)
    (costEq : gcCost=1+3*(result.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : result.next≤ceiling.heap)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect parsed.eval.data.next gcState.data.heap gcState.data.next resultPtr leftHeap leftNext leftRoot)
    {arguments first tail environment aliasPointer : Ptr} {printed : AssemblyLisp.EvalState}
    {events : List X86.BiosEvent}
    (found : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) arguments=some (first,tail))
    (oldEnvironment : OldPtr parsed.eval.data.next environment)
    (printSource : PrintBuiltinCost browserPrintContext after.spelling
      (AssemblyLisp.collect gcState leftHeap leftNext) arguments first environment printed aliasPointer events printCost)
    (outputRoom : w.output.length+events.length≤262144) (eventRoom : w.events.length+events.length≤524288)
    (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env printer)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap parsed.eval.data.next gcState.data.next (result.next-gcState.data.next)
    let next := parsed.eval.data.next+(result.next-gcState.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=parsed.eval.data.next+shape.cells ∧ next=parsed.eval.data.next+shape.cells ∧
      LaidOut parsed.eval.data.next leftHeap parsed.eval.data.next leftRoot leftPlan ∧
      LaidOut parsed.eval.data.next heap parsed.eval.data.next (mapPtr (C.renumber parsed.eval.data.next gcState.data.next) result.root) rightPlan ∧
      ∃ targetPrinted collectActions s' m' w' printActions s'' w'' sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 parsed.eval.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber parsed.eval.data.next gcState.data.next) result.root))],w'⟩ ∧
        BrowserRun b printActions
          ⟨s',caller,RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) arguments)
            (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) environment) caller,w'⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 parsed.eval.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)] ++
            [.basic .drop] ++ RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) arguments)
              (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) environment) caller,w⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        RawRecordEvaluationState env bounds targetPrinted after ((fuel-gcCost)-(printCost+1))
          ((steps+BitVec.ofNat 32 gcCost)+BitVec.ofNat 32 (printCost+1)) pending hits s'' m' dynamic ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect (FieldLift.state after gcState) heap next)
          (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) arguments) (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) first)
          (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) environment) targetPrinted aliasPointer events printCost ∧
        PrintBuiltinCost browserPrintContext after.spelling (AssemblyLisp.collect (FieldLift.state after gcState) heap next)
          (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) arguments) (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) first)
          (mapPtr (relocate leftPlan rightPlan parsed.eval.data.next) environment) targetPrinted
          (decodePrintWord (X86.encodePtr aliasPointer)) events printCost ∧
        targetPrinted.world=printed.world ∧ targetPrinted.data.heap=heap ∧ targetPrinted.data.next=next ∧
        OldClosed heap next ∧ Encodable (decodePrintWord (X86.encodePtr aliasPointer)) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w w'' events := by
  obtain ⟨actions,sRead,mRead,wRead,dynamicRead,consumed,readRun,readState,readMem,readEncoded,
    below,atomic,readerMemory,pages,growth,sourceEffects,readEffects,input,globals,bytes,included,atoms⟩:=actualRead
  exact partial_children_collect_then_print (st:=parsed.eval)
    (read_cost_erases browserReaderContext readSource) valid rfl stable included atoms head sourceTail
    profile maximum inputs source costEq encoded capacity left found oldEnvironment printSource
    outputRoom eventRoom b printer printerBindings address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_cost_field_lift
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_print
#print axioms SectorLisp.WasmBridge.RawGcBoundary.partial_children_collect_then_print
#print axioms SectorLisp.WasmBridge.RawGcBoundary.original_native_read_children_collect_then_print
