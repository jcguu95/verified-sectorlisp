import SectorLispWasm.RepairedMixedGcPrintTransport
import SectorLispWasm.RepairedRawGcThenEq
import SectorLispWasm.RepairedRawPrintWordSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Complete actual native16/drop/PRINT from either original mixed-GC
    outcome. The original PRINT alias remains allowed while the machine
    returns its exact zero-extended AX. No result-fit/global heap-window,
    target PRINT/run/state or synthetic callee premise is supplied.
    GC-entry runtime, finite copy/fuel/peak/host room, old-prefix closure,
    old environment and the one selected fetch duty remain explicit. -/
theorem raw_collect_then_print_alias
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {ceiling : RepairedReader.EvaluationCeiling}
    {fuel gcCost printCost mark sourceFuel : Nat} {pointer : Ptr} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] (gcCost+printCost+1) ceiling names fuel
      steps pending hits s caller m w dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (costEq : gcCost=1+3*(result.next-st.data.next)) (encoded : Encodable pointer)
    (order : mark≤st.data.next) (capacity : result.next≤ceiling.heap)
    (closed : OldClosed st.data.heap mark)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect mark st.data.heap st.data.next pointer leftHeap leftNext leftRoot)
    {arguments first tail environment aliasPointer : Ptr} {printed : AssemblyLisp.EvalState}
    {events : List X86.BiosEvent}
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,tail))
    (firstAtomic : FetchAtomicOutside mark leftNext arguments first tail)
    (oldEnvironment : OldPtr mark environment)
    (printSource : PrintBuiltinCost browserPrintContext names.spelling
      (AssemblyLisp.collect st leftHeap leftNext) arguments first environment printed aliasPointer events printCost)
    (outputRoom : w.output.length+events.length≤262144) (eventRoom : w.events.length+events.length≤524288)
    (b : HostBindings) (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env printer)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap mark st.data.next (result.next-st.data.next)
    let next := mark+(result.next-st.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ next=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark heap mark (mapPtr (C.renumber mark st.data.next) result.root) rightPlan ∧
      ∃ targetPrinted collectActions s' m' w' printActions s'' w'' sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root))],w'⟩ ∧
        BrowserRun b printActions
          ⟨s',caller,RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan mark) arguments)
            (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w'⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] ++
            [.basic .drop] ++ RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan mark) arguments)
              (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
          ⟨s'',caller,[const32 ((X86.encodePtr aliasPointer).setWidth 32)],w''⟩ ∧
        RawRecordEvaluationState env bounds targetPrinted names ((fuel-gcCost)-(printCost+1))
          ((steps+BitVec.ofNat 32 gcCost)+BitVec.ofNat 32 (printCost+1)) pending hits s'' m' dynamic ∧
        PrintBuiltinCost browserPrintContext names.spelling (AssemblyLisp.collect st heap next)
          (mapPtr (relocate leftPlan rightPlan mark) arguments) (mapPtr (relocate leftPlan rightPlan mark) first)
          (mapPtr (relocate leftPlan rightPlan mark) environment) targetPrinted aliasPointer events printCost ∧
        PrintBuiltinCost browserPrintContext names.spelling (AssemblyLisp.collect st heap next)
          (mapPtr (relocate leftPlan rightPlan mark) arguments) (mapPtr (relocate leftPlan rightPlan mark) first)
          (mapPtr (relocate leftPlan rightPlan mark) environment) targetPrinted
          (decodePrintWord (X86.encodePtr aliasPointer)) events printCost ∧
        targetPrinted.world=printed.world ∧ targetPrinted.data.heap=heap ∧ targetPrinted.data.next=next ∧
        OldClosed heap next ∧ Encodable (decodePrintWord (X86.encodePtr aliasPointer)) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w w'' events := by
  dsimp only
  have collectInputs : RawRecordEvaluationInputs env bounds st [] gcCost ceiling names fuel
      steps pending hits s caller m w dynamic :=
    {inputs with enough:=by have enough:=inputs.enough;omega}
  obtain ⟨collectActions,s',m',w',collectRun,state,rootEncoded,growth,effects,input'⟩:=
    raw_finite_collect_simulation profile maximum collectInputs source costEq encoded order capacity b address binding closure
  have right : C.HeapCollect mark st.data.heap st.data.next pointer
      (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
      (mark+(result.next-st.data.next)) (mapPtr (C.renumber mark st.data.next) result.root) :=
    .run (copy_logical_car_first source)
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩:=
    heap_collect_closed_field_bijection left right order closed
  have heapFields : MixedPrint.HeapFields leftPlan rightPlan mark (AssemblyLisp.collect st leftHeap leftNext)
      (AssemblyLisp.collect st (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
        (mark+(result.next-st.data.next))) := fun address p q found=>(fields address p q).mp found
  obtain ⟨targetPrinted,targetPrint,targetWorld,targetData,targetAtomic,targetCache⟩:=
    MixedPrint.builtin_cost heapFields (show mark+(result.next-st.data.next)=leftNext from rightCount.trans leftCount.symm) rfl printSource
  rw [←relocate_old_pointer leftPlan rightPlan mark oldEnvironment] at targetPrint
  have targetFound:=relocate_selected_fetch_outside (rightNext:=mark+(result.next-st.data.next)) leftCount fields found firstAtomic
  have enough : printCost+1≤fuel-gcCost := by have enough:=inputs.enough;omega
  have noMutations : w'.mutations=[] := effects.mutations.trans inputs.noMutations
  have actualOutput : w'.output=w.output := by simpa using effects.output
  have actualEvents : w'.events=w.events := by simpa using effects.events
  obtain ⟨printActions,s'',w'',printRun,post,canonical,printEncoded,printEffects⟩:=
    raw_apply_print_alias_word env bounds b printer printerBindings _ targetPrinted names
      (mapPtr (relocate leftPlan rightPlan mark) arguments) (mapPtr (relocate leftPlan rightPlan mark) first)
      (mapPtr (relocate leftPlan rightPlan mark) tail) (mapPtr (relocate leftPlan rightPlan mark) environment)
      aliasPointer events printCost targetPrint targetFound (fuel-gcCost) (steps+BitVec.ofNat 32 gcCost)
      pending hits s' m' caller w' dynamic state inputs.instanceEq enough noMutations
      (by simpa only [actualOutput] using outputRoom) (by simpa only [actualEvents] using eventRoom)
  let printCode:=RepairedReader.applyCall (.atom 28) (mapPtr (relocate leftPlan rightPlan mark) arguments)
    (mapPtr (relocate leftPlan rightPlan mark) environment) caller
  let suffix:=[.basic .drop] ++ printCode
  have collectRest : BrowserRun b collectActions
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] ++ suffix,w⟩
      ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root)),.basic .drop] ++ printCode,w'⟩ := by
    simpa [appendBrowserConfig,suffix] using browser_run_append collectRun suffix
  have dropped : ReduceTrans
      (s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root)),.basic .drop])
      (s',caller,[]) := .tail .refl (.simple (.drop))
  obtain ⟨dropActions,dropRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_append dropped printCode) b w'
  have dropPrint:=browser_run_trans (by simpa only [List.nil_append] using dropRun) printRun
  have sequence:=browser_run_trans collectRest dropPrint
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,targetPrinted,
    collectActions,s',m',w',printActions,s'',w'',_,collectRun,printRun,
    by simpa only [suffix,List.append_assoc] using sequence,post,targetPrint,canonical,targetWorld,
    congrArg Lisp.State.heap targetData,congrArg Lisp.State.next targetData,
    heap_collect_closed right order closed,printEncoded,growth,by simpa using effects.trans printEffects⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_print_alias
