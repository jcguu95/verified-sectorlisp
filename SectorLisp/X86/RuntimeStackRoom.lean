import SectorLisp.AssemblyConcreteStackResources
import SectorLisp.AssemblyConcreteAtomicFrame

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Shared recursive entry resources. The spare limit protects an inclusive
RAM interval; atomic fields are separated from every stack byte reserved for
this call. This type supplies no CPU execution or memory representation. -/
structure RuntimeStackRoom (semantic : RuntimeEvalState) (machine : State) (limit reserve : Nat) : Prop where
  lower : 512+reserve≤(machine.regs .sp).toNat
  upper : (machine.regs .sp).toNat+1<32768
  spare : limit+1≤(machine.regs .sp).toNat-reserve
  atomic : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
    symbol+3<(machine.regs .sp).toNat-reserve

/-- One arithmetic transport covers actual CALL entries and tail transfers.
The entry SP equality must come from decoded instruction or caller-post
proofs. The atomic equality is separately proved by complete Lisp semantics. -/
theorem runtime_stack_room_child {input output : RuntimeEvalState} {before childEntry : State}
    {limit parentReserve childReserve offset : Nat}
    (room : RuntimeStackRoom input before limit parentReserve)
    (covered : offset+childReserve≤parentReserve)
    (stack : childEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 offset)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    RuntimeStackRoom output childEntry limit childReserve := by
  have child := AssemblyConcrete.stack_reserve_child_word covered room.lower stack
  refine ⟨child.2,?_,?_,?_⟩
  · rw [child.1]
    have upper := room.upper
    omega
  · rw [child.1]
    exact AssemblyConcrete.stack_reserve_child_frontier covered room.lower room.spare
  · intro symbol car cdr defined
    rw [fields] at defined
    rw [child.1]
    exact AssemblyConcrete.stack_reserve_child_atomic covered room.lower (room.atomic symbol car cdr defined)

/-- The same entry state can use any smaller reserve; no additional RAM or
machine premise is introduced when a conservative policy bound is weakened. -/
theorem runtime_stack_room_weaken {semantic : RuntimeEvalState} {machine : State}
    {limit parentReserve childReserve : Nat} (room : RuntimeStackRoom semantic machine limit parentReserve)
    (covered : childReserve≤parentReserve) : RuntimeStackRoom semantic machine limit childReserve := by
  refine ⟨by have lower := room.lower; omega,room.upper,?_,?_⟩
  · have spare := room.spare
    omega
  · intro symbol car cdr defined
    have atomic := room.atomic symbol car cdr defined
    omega

/-- A local actual prefix using at most the reserved bytes obtains the strict
symbol/spare separation required by the existing assembly branch theorems. -/
theorem runtime_stack_room_prefix_floor {semantic : RuntimeEvalState} {machine : State}
    {limit reserve used : Nat} (room : RuntimeStackRoom semantic machine limit reserve)
    (covered : used≤reserve) :
    512+used≤(machine.regs .sp).toNat ∧ limit<(machine.regs .sp).toNat-used ∧
      (∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<(machine.regs .sp).toNat-used) := by
  refine ⟨by have lower := room.lower; omega,?_,?_⟩
  · have spare := room.spare
    omega
  · intro symbol car cdr defined
    have atomic := room.atomic symbol car cdr defined
    omega

/-- Actual application child offsets are8 for Evlis,6 for Apply and4 for GC.
The post-Evlis and post-Apply atomic maps are derived from the finite concrete
semantics, so initial room suffices for all three states. The actual entry SP
identities remain supplied by the corresponding decoded entry contracts. -/
theorem runtime_application_stack_rooms {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : RuntimeEvalState} {before evlisEntry applyEntry gcEntry : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (room : RuntimeStackRoom input before limit (applicationStackReserve policy current result evlisReserve applyReserve))
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (evlisStack : evlisEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 8)
    (applyStack : applyEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 6)
    (gcStack : gcEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 4) :
    RuntimeStackRoom input evlisEntry limit evlisReserve ∧
      RuntimeStackRoom middle applyEntry limit applyReserve ∧
      RuntimeStackRoom current gcEntry limit (policy.gcReserve current result) := by
  have bounds := application_stack_reserve_bounds policy current result evlisReserve applyReserve
  exact ⟨runtime_stack_room_child room bounds.2.1 evlisStack rfl,
    runtime_stack_room_child room bounds.2.2.1 applyStack (evlis_atomic_fields evlisRun),
    runtime_stack_room_child room bounds.2.2.2 gcStack ((apply_atomic_fields applyRun).trans (evlis_atomic_fields evlisRun))⟩

/-- Evlis head and saved-tail calls both enter four bytes below the parent;
the tail-state field map follows from concrete head Eval. -/
theorem runtime_evlis_stack_rooms {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before headEntry tailEntry : State} {limit headReserve tailReserve : Nat}
    {head environment value : Ptr} {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (evlisStackReserve headReserve tailReserve))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value events)
    (headStack : headEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 4)
    (tailStack : tailEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 4) :
    RuntimeStackRoom input headEntry limit headReserve ∧ RuntimeStackRoom middle tailEntry limit tailReserve := by
  have bounds := evlis_stack_reserve_bounds headReserve tailReserve
  exact ⟨runtime_stack_room_child room bounds.2.1 headStack rfl,
    runtime_stack_room_child room bounds.2.2 tailStack (eval_atomic_fields headRun)⟩

/-- Predicate Eval enters four bytes below Evcon; selected-body Eval or
skipped-tail Evcon is a tail transfer at the original SP. Both use the actual
post-predicate atomic map, without an opaque primitive frame assumption. -/
theorem runtime_evcon_stack_rooms {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before predicateEntry continuationEntry : State} {limit predicateReserve continuationReserve : Nat}
    {test environment value : Ptr} {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (evconStackReserve predicateReserve continuationReserve))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle value events)
    (predicateStack : predicateEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 4)
    (continuationStack : continuationEntry.regs .sp=before.regs .sp) :
    RuntimeStackRoom input predicateEntry limit predicateReserve ∧
      RuntimeStackRoom middle continuationEntry limit continuationReserve := by
  have bounds := evcon_stack_reserve_bounds predicateReserve continuationReserve
  have zeroStack : continuationEntry.regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using continuationStack
  exact ⟨runtime_stack_room_child room bounds.2.1 predicateStack rfl,
    runtime_stack_room_child room (by simpa only [Nat.zero_add] using bounds.2.2) zeroStack (eval_atomic_fields predicateRun)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_stack_room_child
#print axioms SectorLisp.X86.runtime_stack_room_weaken
#print axioms SectorLisp.X86.runtime_stack_room_prefix_floor
#print axioms SectorLisp.X86.runtime_application_stack_rooms
#print axioms SectorLisp.X86.runtime_evlis_stack_rooms
#print axioms SectorLisp.X86.runtime_evcon_stack_rooms
