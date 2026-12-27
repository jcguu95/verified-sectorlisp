import SectorLispWasm.RepairedPrintAliasReadAssembly
import SectorLispWasm.RepairedRawCertifiedSourceCost

namespace SectorLisp.WasmBridge.OriginalCertificateGap
open RepairedReader PrintAliasContext Wasm SlispCompiler.Wasm

/-- The existing all18 exact certificate necessarily narrows every PRINT
    result. This is a property of that certificate, not the original source. -/
theorem certified_print_fits {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (certificate : RawRecordCertifiedApplyCost metadata ceiling st (.atom 28) arguments environment
      out result events cost before after) : PrintResultFits result := by
  cases certificate <;> simp_all [AssemblyLisp.builtinKind]

/-- The complete original initialized READ reaches a genuine PRINT source
    with both the canonical atom and cell9088 alias, at the same state/cost/I-O.
    Ordinary ample capacities certify the atom branch, while no capacity can
    certify the original cell branch in the existing exact all18 relation.
    This is certificate incompleteness, not a runtime counterexample for all
    refinement directions. No original READ/heap or future run is a premise. -/
theorem original_read_print_certificate_gap (ceiling : EvaluationCeiling)
    (heapRoom : 10008≤ceiling.heap) (atomRoom : 480≤ceiling.atoms) :
    ∃ parsed readEvents out events,
      ReadCost browserReaderContext (InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩)
        parsed (.cell 10006) readEvents 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=observedNames.records ∧ parsed.finish=480 ∧
      RawRecordNamedApplyCost RecordConcrete.carriedMetadata
        (AssemblyLisp.alloc (ParseBoundary.source parsed.eval (some [])) (.atom 47) (.atom 0))
        (.atom 28) (.cell 10007) (.atom 0) out (.atom 3584) events 5 observedNames observedNames ∧
      RawRecordNamedApplyCost RecordConcrete.carriedMetadata
        (AssemblyLisp.alloc (ParseBoundary.source parsed.eval (some [])) (.atom 47) (.atom 0))
        (.atom 28) (.cell 10007) (.atom 0) out (.cell 9088) events 5 observedNames observedNames ∧
      RawRecordCertifiedApplyCost RecordConcrete.carriedMetadata ceiling
        (AssemblyLisp.alloc (ParseBoundary.source parsed.eval (some [])) (.atom 47) (.atom 0))
        (.atom 28) (.cell 10007) (.atom 0) out (.atom 3584) events 5 observedNames observedNames ∧
      (∀ otherCeiling, ¬RawRecordCertifiedApplyCost RecordConcrete.carriedMetadata otherCeiling
        (AssemblyLisp.alloc (ParseBoundary.source parsed.eval (some [])) (.atom 47) (.atom 0))
        (.atom 28) (.cell 10007) (.atom 0) out (.cell 9088) events 5 observedNames observedNames) ∧
      events.length=2 := by
  obtain ⟨parsed,readEvents,read,count,records,finish,keys,shell⟩:=PrintAliasReadAssembly.original_read
  let initial:=AssemblyLisp.alloc (ParseBoundary.source parsed.eval (some [])) (.atom 47) (.atom 0)
  have found : AssemblyLisp.fetch initial (.cell 10007)=some (.atom 47,.atom 0) := by
    simp [initial,ParseBoundary.source,AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write,count]
  obtain ⟨out,events,canonical,aliasSource,eventCount⟩:=eq_print_alias_sources initial observedNames.spelling
    (.cell 10007) (.atom 0) (by simp) observed_eq_spelling
    (by change 9088<parsed.eval.data.next+1;omega)
  have canonicalNamed : RawRecordNamedPrintCost RecordConcrete.carriedMetadata initial (.cell 10007)
      (.atom 47) (.atom 0) out (.atom 3584) events 4 observedNames observedNames :=
    ⟨rfl,True.intro,canonical⟩
  have aliasNamed : RawRecordNamedPrintCost RecordConcrete.carriedMetadata initial (.cell 10007)
      (.atom 47) (.atom 0) out (.cell 9088) events 4 observedNames observedNames :=
    ⟨rfl,True.intro,aliasSource⟩
  have resources : SourceNodeResources ceiling out observedNames := by
    obtain ⟨registers,requests,execution,returned,live,rfl,eventEq⟩:=canonical
    exact ⟨by change parsed.eval.data.next+1≤ceiling.heap;omega,atomRoom⟩
  have certified : RawRecordCertifiedApplyCost RecordConcrete.carriedMetadata ceiling initial
      (.atom 28) (.cell 10007) (.atom 0) out (.atom 3584) events 5 observedNames observedNames :=
    .print (by decide) found canonicalNamed (by change 3584<32768;decide) resources
  have impossible (otherCeiling : EvaluationCeiling) : ¬RawRecordCertifiedApplyCost
      RecordConcrete.carriedMetadata otherCeiling initial (.atom 28) (.cell 10007) (.atom 0)
      out (.cell 9088) events 5 observedNames observedNames := by
    intro certificate
    have fits:=certified_print_fits certificate
    change 9088<8192 at fits
    omega
  exact ⟨parsed,readEvents,out,events,read,count,records,finish,
    .print (by decide) found canonicalNamed,.print (by decide) found aliasNamed,
    certified,impossible,eventCount⟩

/-- Even with ample capacities, erasure of the existing all18 exact
    certificate is not onto the original allowed PRINT source relation.
    Therefore universal exact-certificate existence cannot close the full
    original scope; its intended refinement direction needs a different proof. -/
theorem exact_apply_certificate_not_complete (ceiling : EvaluationCeiling)
    (heapRoom : 10008≤ceiling.heap) (atomRoom : 480≤ceiling.atoms) :
    ¬(∀ (st out : AssemblyLisp.EvalState) (function arguments environment result : Ptr)
        (events : List X86.BiosEvent) (cost : Nat) (before after : SourceNames),
      RawRecordNamedApplyCost RecordConcrete.carriedMetadata st function arguments environment out result
        events cost before after →
      RawRecordCertifiedApplyCost RecordConcrete.carriedMetadata ceiling st function arguments environment out result
        events cost before after) := by
  intro complete
  obtain ⟨parsed,readEvents,out,events,read,count,records,finish,canonical,aliasSource,certificate,impossible,eventCount⟩:=
    original_read_print_certificate_gap ceiling heapRoom atomRoom
  exact impossible ceiling (complete _ _ _ _ _ _ _ _ _ _ aliasSource)

end SectorLisp.WasmBridge.OriginalCertificateGap
#print axioms SectorLisp.WasmBridge.OriginalCertificateGap.certified_print_fits
#print axioms SectorLisp.WasmBridge.OriginalCertificateGap.original_read_print_certificate_gap
#print axioms SectorLisp.WasmBridge.OriginalCertificateGap.exact_apply_certificate_not_complete
