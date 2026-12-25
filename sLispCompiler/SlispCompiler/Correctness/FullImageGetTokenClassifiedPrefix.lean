/- Source token shape and saved character classify '(' and ')' after the
   complete finite scanner, including whitespace and names. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenReadyScan
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure FullImageTokenClassifiedPrefix (pending : Byte) (token : List Byte) : Prop where
  space : pending.toNat≤32 → token=[]
  delimiter : 32<pending.toNat → pending.toNat≤41 → token=[pending]
  name : 41<pending.toNat → ∀ byte∈token,41<byte.toNat

theorem FullImageTokenClassifiedPrefix.initial (pending : Byte) :
    FullImageTokenClassifiedPrefix pending (appendTokenByte pending []) := by
  refine ⟨?_,?_,?_⟩
  · intro space;simp only [appendTokenByte,ite_eq_left space]
  · intro nonspace _;simp only [appendTokenByte,ite_eq_right (by omega : ¬pending.toNat≤32),List.nil_append]
  · intro name byte member
    have same : byte=pending := by
      simpa only [appendTokenByte,ite_eq_right (by omega : ¬pending.toNat≤32),List.nil_append,List.mem_singleton] using member
    rw [same];exact name

theorem FullImageTokenClassifiedPrefix.repeat {pending fresh : Byte} {token : List Byte}
    (shape : FullImageTokenClassifiedPrefix pending token)
    (loop : tokenDecisionTarget pending fresh=88) :
    FullImageTokenClassifiedPrefix fresh (appendTokenByte fresh token) := by
  have alternatives := (tokenDecision_loop_iff pending fresh).mp loop
  refine ⟨?_,?_,?_⟩
  · intro space
    have oldSpace : pending.toNat≤32 := by rcases alternatives with old | name;exact old;omega
    rw [appendTokenByte,ite_eq_left space,shape.space oldSpace]
  · intro nonspace delimiter
    have oldSpace : pending.toNat≤32 := by rcases alternatives with old | name;exact old;omega
    rw [appendTokenByte,ite_eq_right (by omega : ¬fresh.toNat≤32),shape.space oldSpace,List.nil_append]
  · intro freshName byte member
    rw [appendTokenByte,ite_eq_right (by omega : ¬fresh.toNat≤32)] at member
    rcases List.mem_append.mp member with old | new
    · rcases alternatives with oldSpace | names
      · rw [shape.space oldSpace] at old;cases old
      · exact shape.name names.1 byte old
    · have same : byte=fresh := List.mem_singleton.mp new
      rw [same];exact freshName

theorem FullImageTokenClassifiedPrefix.terminal_character {pending fresh character needle : Byte} {token : List Byte}
    (shape : FullImageTokenClassifiedPrefix pending token)
    (stop : tokenDecisionTarget pending fresh≠88) (saved : character=pending)
    (needleLow : 32<needle.toNat) (needleHigh : needle.toNat≤41) :
    character=needle ↔ token=[needle] := by
  have nonspace : 32<pending.toNat := by
    by_cases space : pending.toNat≤32
    · exact False.elim (stop ((tokenDecision_loop_iff pending fresh).mpr (Or.inl space)))
    · omega
  rw [saved]
  by_cases delimiter : pending.toNat≤41
  · rw [shape.delimiter nonspace delimiter]
    simp only [List.cons.injEq,and_true]
  · have name : 41<pending.toNat := by omega
    have different : pending≠needle := by
      intro same;rw [same] at name;omega
    have notToken : token≠[needle] := by
      intro same
      have high := shape.name name needle (by rw [same];exact List.mem_singleton_self _)
      omega
    exact ⟨fun same => False.elim (different same),fun same => False.elim (notToken same)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenClassifiedPrefix.initial
#print axioms SlispCompiler.Correctness.FullImageTokenClassifiedPrefix.repeat
#print axioms SlispCompiler.Correctness.FullImageTokenClassifiedPrefix.terminal_character
