import SectorLisp.AssemblyPrint
import SectorLisp.LispSemantics
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.AssemblyPrinter SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- The fixed 8086 value renderer preserves actual symbol spellings, the
   dotted marker byte249 and CR/LF requests. It assumes no displayed glyphs.
   Aided by Muse Spark and Codex. -/
mutual
  inductive ValuePrint (context : PrintContext) (names : SymbolNames) :
      Value → List TeletypeRequest → Prop where
    | atom {offset name} : names offset=some name → (∀ byte∈name,byte≠0) →
        ValuePrint context names (.atom offset) (nameRequests context name)
    | list {head tail requests} : ValuePrintTail context names (.cons head tail) (BitVec.ofNat 8 40) requests →
        ValuePrint context names (.cons head tail) requests
  inductive ValuePrintTail (context : PrintContext) (names : SymbolNames) :
      Value → Byte → List TeletypeRequest → Prop where
    | proper {head marker requests} : ValuePrint context names head requests →
        ValuePrintTail context names (.cons head (.atom 0)) marker
          (characterRequests context marker++requests++characterRequests context (BitVec.ofNat 8 41))
    | cons {head tailHead tailRest marker headRequests tailRequests} :
        ValuePrint context names head headRequests →
        ValuePrintTail context names (.cons tailHead tailRest) (BitVec.ofNat 8 32) tailRequests →
        ValuePrintTail context names (.cons head (.cons tailHead tailRest)) marker
          (characterRequests context marker++headRequests++tailRequests)
    | dotted {head offset marker headRequests tailRequests} : offset≠0 →
        ValuePrint context names head headRequests → ValuePrint context names (.atom offset) tailRequests →
        ValuePrintTail context names (.cons head (.atom offset)) marker
          (characterRequests context marker++headRequests++characterRequests context (BitVec.ofNat 8 249)++
            tailRequests++characterRequests context (BitVec.ofNat 8 41))
end

macro "full_image_print_language_branches" : tactic => `(tactic| (
  next =>
    intro offset name registers named nonzero
    exact ⟨.atom offset,Represents.atom offset,ValuePrint.atom named nonzero⟩
  next =>
    intro address registers out requests listRun listIH
    obtain ⟨head,tail,value,rendered⟩ := listIH
    exact ⟨.cons head tail,value,ValuePrint.list rendered⟩
  next =>
    intro address head marker registers middle headRequests fields headRun headIH
    obtain ⟨tree,value,rendered⟩ := headIH
    exact ⟨tree,.atom 0,Represents.cons fields value (Represents.atom 0),ValuePrintTail.proper rendered⟩
  next =>
    intro address head tailAddress marker registers middle out headRequests tailRequests fields headRun tailRun headIH tailIH
    obtain ⟨headTree,headValue,headRendered⟩ := headIH
    obtain ⟨tailHead,tailRest,tailValue,tailRendered⟩ := tailIH
    exact ⟨headTree,.cons tailHead tailRest,Represents.cons fields headValue tailValue,
      ValuePrintTail.cons headRendered tailRendered⟩
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests fields positive headRun tailRun headIH tailIH
    obtain ⟨headTree,headValue,headRendered⟩ := headIH
    obtain ⟨tailTree,tailValue,tailRendered⟩ := tailIH
    have same : tailTree=.atom tailOffset := by cases tailValue; rfl
    subst tailTree
    exact ⟨headTree,.atom tailOffset,Represents.cons fields headValue (Represents.atom tailOffset),
      ValuePrintTail.dotted positive headRendered tailRendered⟩
))

theorem fullImage_print_object_language_value {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {object : Ptr} {before after : PrintRegisters} {requests : List TeletypeRequest}
    (run : PrintObject context semantic names object before after requests) :
    ∃ tree,Represents semantic.data.heap object tree ∧ ValuePrint context names tree requests := by
  refine PrintObject.rec
    (motive_1:=fun object before after requests _ =>
      ∃ tree,Represents semantic.data.heap object tree ∧ ValuePrint context names tree requests)
    (motive_2:=fun address marker before after requests _ =>
      ∃ head tail,Represents semantic.data.heap (.cell address) (.cons head tail) ∧
        ValuePrintTail context names (.cons head tail) marker requests)
    ?_ ?_ ?_ ?_ ?_ run
  full_image_print_language_branches

theorem fullImage_print_list_language_value {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {before after : PrintRegisters}
    {requests : List TeletypeRequest} (run : PrintList context semantic names address marker before after requests) :
    ∃ head tail,Represents semantic.data.heap (.cell address) (.cons head tail) ∧
      ValuePrintTail context names (.cons head tail) marker requests := by
  refine PrintList.rec
    (motive_1:=fun object before after requests _ =>
      ∃ tree,Represents semantic.data.heap object tree ∧ ValuePrint context names tree requests)
    (motive_2:=fun address marker before after requests _ =>
      ∃ head tail,Represents semantic.data.heap (.cell address) (.cons head tail) ∧
        ValuePrintTail context names (.cons head tail) marker requests)
    ?_ ?_ ?_ ?_ ?_ run
  full_image_print_language_branches

/- The empty argument marker produces a newline and still prints its actual
   fetched first value. This is the selected assembly profile's observation. -/
inductive ValuePrintObservation (context : PrintContext) (names : SymbolNames) :
    List Lisp.IoEvent → List TeletypeRequest → Prop where
  | object {tree requests} : ValuePrint context names tree requests →
      ValuePrintObservation context names [.printObject tree] requests
  | newlineObject {tree requests} : ValuePrint context names tree requests →
      ValuePrintObservation context names [.newline,.printObject tree]
        (characterRequests context (BitVec.ofNat 8 13)++requests)

theorem fullImage_print_arguments_language_value {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {arguments first : Ptr} {before after : PrintRegisters} {requests : List TeletypeRequest}
    (run : PrintArguments context semantic names arguments first before after requests) :
    ∃ tree observations,Represents semantic.data.heap first tree ∧
      ValuePrintObservation context names observations requests ∧
      observations=(if arguments=.atom 0 then [.newline,.printObject tree] else [.printObject tree]) := by
  cases run with
  | empty printed =>
    obtain ⟨tree,value,rendered⟩ := fullImage_print_object_language_value printed
    exact ⟨tree,[.newline,.printObject tree],value,ValuePrintObservation.newlineObject rendered,by simp⟩
  | nonempty positive printed =>
    obtain ⟨tree,value,rendered⟩ := fullImage_print_object_language_value printed
    exact ⟨tree,[.printObject tree],value,ValuePrintObservation.object rendered,by rw [ite_eq_right positive]⟩

theorem fullImage_print_builtin_language_observation {context : PrintContext} {names : SymbolNames}
    {semantic out : AssemblyLisp.EvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (run : PrintBuiltin context names semantic arguments first environment out result events) :
    ∃ tree observations requests,Represents semantic.data.heap first tree ∧
      ValuePrintObservation context names observations requests ∧
      observations=(if arguments=.atom 0 then [.newline,.printObject tree] else [.printObject tree]) ∧
      events=requests.map BiosEvent.teletype ∧ out=printedState semantic requests := by
  obtain ⟨registers,requests,printed,returned,bounded,equal,trace⟩ := run
  obtain ⟨tree,observations,value,rendered,choice⟩ := fullImage_print_arguments_language_value printed
  exact ⟨tree,observations,requests,value,rendered,choice,trace,equal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_print_object_language_value
#print axioms SlispCompiler.Correctness.fullImage_print_list_language_value
#print axioms SlispCompiler.Correctness.fullImage_print_arguments_language_value
#print axioms SlispCompiler.Correctness.fullImage_print_builtin_language_observation
