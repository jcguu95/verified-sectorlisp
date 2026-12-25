import SlispCompiler.Correctness.FullImageReadLanguageValue
import SlispCompiler.Correctness.FullImagePrintLanguageValue
import SectorLisp.AssemblyConcretePrimitiveState
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxHeartbeats 4000000
/- Attach abstract language objects to actual primitive effects, while keeping
   all name/cache/world states, raw results and exact BIOS events.
   Aided by Muse Spark and Codex. -/
def ReadLanguageEffect (context : AssemblyReader.ReaderContext)
    (st : RuntimeEvalState) (arguments first environment : Ptr) (out : RuntimeEvalState)
    (result : Ptr) (events : List BiosEvent) (tree : Value) : Prop :=
  ReadEffect context st arguments first environment out result events ∧
  Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result

def PrintLanguageEffect (context : AssemblyPrinter.PrintContext)
    (st : RuntimeEvalState) (arguments first environment : Ptr) (out : RuntimeEvalState)
    (result : Ptr) (events : List BiosEvent) (observations : List Lisp.IoEvent) : Prop :=
  PrintEffect context st arguments first environment out result events ∧
  ∃ tree requests,Represents st.eval.data.heap first tree ∧
    ValuePrintObservation context (runtimeNames st) observations requests ∧
    observations=(if arguments=.atom 0 then [.newline,.printObject tree] else [.printObject tree]) ∧
    events=requests.map BiosEvent.teletype ∧ out.eval=AssemblyPrinter.printedState st.eval requests

theorem fullImage_read_effect_language {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect context st arguments first environment out result events) :
    ∃ tree,ReadLanguageEffect context st arguments first environment out result events tree := by
  cases effect with
  | realized fetched read =>
    obtain ⟨tree,readable,built⟩ := fullImage_read_language_value read
    exact ⟨tree,ReadEffect.realized fetched read,readable,built⟩

theorem fullImage_print_effect_language {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect context st arguments first environment out result events) :
    ∃ observations,PrintLanguageEffect context st arguments first environment out result events observations := by
  cases effect with
  | realized printed =>
    obtain ⟨tree,observations,requests,value,rendered,choice,eventsEqual,stateEqual⟩ :=
      fullImage_print_builtin_language_observation printed
    exact ⟨observations,PrintEffect.realized printed,tree,requests,value,rendered,choice,eventsEqual,stateEqual⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_effect_language
#print axioms SlispCompiler.Correctness.fullImage_print_effect_language
