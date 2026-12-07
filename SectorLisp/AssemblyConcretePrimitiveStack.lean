import SectorLisp.AssemblyConcreteStackBudget
import SectorLisp.AssemblyReadStack
import SectorLisp.AssemblyPrintArgumentsBudget

namespace SectorLisp.AssemblyConcrete

open X86 AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Concrete READ with its particular finite reader stack derivation.
The initial cache, final metadata, result and events match ReadEffect exactly.
Heap, scratch, spare-region and firmware conditions remain separate. -/
inductive ReadEffectStack (context : AssemblyReader.ReaderContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Nat → Prop where
  | realized {st out arguments first rest environment result events budget} :
      AssemblyLisp.fetch st.eval arguments=some (first,rest) →
      AssemblyReader.ReadStack context (readerInput st) out result events budget →
      ReadEffectStack context st arguments first environment (readerOutput out) result events budget

/-- Concrete PRINT with a particular argument-printer reserve. The raw AX
result and exact teletype requests are retained, including the NIL-marker CR.
The carried name records/frontier stay unchanged. -/
inductive PrintEffectStack (context : PrintContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Nat → Prop where
  | realized {st arguments first environment registers requests result reserve} :
      PrintArgumentsBudget context st.eval (runtimeNames st) arguments first
        ⟨BitVec.ofNat 16 28,encodePtr environment⟩ registers requests reserve →
      registers.ax=encodePtr result → PtrInHeap st.eval.data.next result →
      PrintEffectStack context st arguments first environment (runtimePrinted st requests) result
        (requests.map BiosEvent.teletype) reserve

theorem read_effect_stack_erases {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (certificate : ReadEffectStack context st arguments first environment out result events budget) :
    ReadEffect context st arguments first environment out result events := by
  cases certificate with
  | realized fetched reader =>
    exact ReadEffect.realized fetched (AssemblyReader.read_stack_semantics reader)

theorem read_effect_has_stack {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect context st arguments first environment out result events) :
    ∃ budget, ReadEffectStack context st arguments first environment out result events budget := by
  cases effect with
  | realized fetched reader =>
    obtain ⟨budget,certificate⟩ := AssemblyReader.read_stack_exists reader
    exact ⟨budget,ReadEffectStack.realized fetched certificate⟩

theorem read_effect_stack_lower {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (certificate : ReadEffectStack context st arguments first environment out result events budget) :
    16≤budget := by
  cases certificate with
  | realized fetched reader =>
    cases reader
    exact Nat.le_max_left _ _

theorem print_effect_stack_erases {context : PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (certificate : PrintEffectStack context st arguments first environment out result events reserve) :
    PrintEffect context st arguments first environment out result events := by
  cases certificate with
  | @realized st arguments first environment registers requests result reserve printed resultWord resultBound =>
    exact PrintEffect.realized ⟨registers,requests,print_arguments_budget_erases printed,
      resultWord,resultBound,rfl,rfl⟩

theorem print_effect_has_stack {context : PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect context st arguments first environment out result events) :
    ∃ reserve, PrintEffectStack context st arguments first environment out result events reserve := by
  cases effect with
  | @realized st logicalOutput arguments first environment result events meaning =>
    obtain ⟨registers,requests,printed,resultWord,resultBound,outputEq,eventsEq⟩ := meaning
    subst logicalOutput
    subst events
    obtain ⟨reserve,budget⟩ := print_arguments_has_budget printed
    exact ⟨reserve,PrintEffectStack.realized budget resultWord resultBound⟩

theorem print_effect_stack_lower {context : PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (certificate : PrintEffectStack context st arguments first environment out result events reserve) :
    8≤reserve := by
  cases certificate with
  | realized printed resultWord resultBound => exact print_arguments_budget_lower printed

/-- Local adequacy means a real semantic stack certificate fits the selected
policy entry. This is a semantic witness, not a successful CPU child or a RAM
postcondition. The complete recursive refinement must derive it at every leaf. -/
def ReadStackFits (policy : StackPolicy) (context : AssemblyReader.ReaderContext)
    (st : RuntimeEvalState) (arguments first environment : Ptr) (out : RuntimeEvalState)
    (result : Ptr) (events : List BiosEvent) : Prop :=
  ∃ budget, ReadEffectStack context st arguments first environment out result events budget ∧
    budget≤policy.readReserve st arguments

def PrintStackFits (policy : StackPolicy) (context : PrintContext)
    (st : RuntimeEvalState) (arguments first environment : Ptr) (out : RuntimeEvalState)
    (result : Ptr) (events : List BiosEvent) : Prop :=
  ∃ reserve, PrintEffectStack context st arguments first environment out result events reserve ∧
    reserve≤policy.printReserve st arguments

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.read_effect_stack_erases
#print axioms SectorLisp.AssemblyConcrete.read_effect_has_stack
#print axioms SectorLisp.AssemblyConcrete.read_effect_stack_lower
#print axioms SectorLisp.AssemblyConcrete.print_effect_stack_erases
#print axioms SectorLisp.AssemblyConcrete.print_effect_has_stack
#print axioms SectorLisp.AssemblyConcrete.print_effect_stack_lower
