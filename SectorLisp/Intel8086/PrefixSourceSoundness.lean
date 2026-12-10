import SectorLisp.Intel8086.Decode

namespace SectorLisp.Intel8086.PrefixSourceSoundness

open Decode

/-- NEW relation, independent of the unavailable historical PrefixBytes.
It records exactly the current Decode.rawPrefix classification; proving this
classifier agrees with a separate manual encoding table is a different task. -/
def byteToRawPrefix (encoded : Byte) (raw : RawPrefix) : Prop :=
  Decode.rawPrefix encoded = some raw

/-- NEW source correspondence relation: each consumed byte is classified
by the actual current decoder, in original left-to-right order. -/
inductive PrefixBytes : List Byte → RawPrefixes → Prop where
  | nil : PrefixBytes [] []
  | cons (head : Byte) (item : RawPrefix) (encoded : List Byte) (raw : RawPrefixes)
      (recognized : byteToRawPrefix head item) (rest : PrefixBytes encoded raw) :
      PrefixBytes (head :: encoded) (item :: raw)

theorem prefixes_sound_consumed (fuel : Nat) (reversed : RawPrefixes) (input : List Byte) :
    ∃ encoded raw, input = encoded ++ (prefixes fuel reversed input).2 ∧
      PrefixBytes encoded raw ∧
      (prefixes fuel reversed input).1 = reversed.reverse ++ raw ∧ encoded.length ≤ fuel := by
  induction fuel generalizing reversed input with
  | zero => exact ⟨[], [], rfl, .nil, by simp [prefixes], by simp⟩
  | succ fuel ih =>
      cases input with
      | nil => exact ⟨[], [], rfl, .nil, by simp [prefixes], by simp⟩
      | cons head rest =>
          cases recognized : rawPrefix head with
          | none =>
              exact ⟨[], [], by simp [prefixes, recognized], .nil, by simp [prefixes, recognized], by simp⟩
          | some item =>
              obtain ⟨encoded, raw, source, form, order, bounded⟩ := ih (item :: reversed) rest
              refine ⟨head :: encoded, item :: raw, ?_, .cons head item encoded raw recognized form, ?_, ?_⟩
              · simpa [prefixes, recognized] using congrArg (List.cons head) source
              · simpa [prefixes, recognized, List.reverse_cons, List.append_assoc] using order
              · simpa using Nat.succ_le_succ bounded

theorem prefixes_stops_at_nonprefix (fuel : Nat) (reversed : RawPrefixes) (input : List Byte)
    (bounded : input.length ≤ fuel) :
    (prefixes fuel reversed input).2 = [] ∨
      ∃ head rest, (prefixes fuel reversed input).2 = head :: rest ∧ rawPrefix head = none := by
  induction fuel generalizing reversed input with
  | zero =>
      have empty : input = [] := by simpa using bounded
      subst input
      exact Or.inl rfl
  | succ fuel ih =>
      cases input with
      | nil => exact Or.inl rfl
      | cons head rest =>
          cases recognized : rawPrefix head with
          | none => exact Or.inr ⟨head, rest, by simp [prefixes, recognized], recognized⟩
          | some item =>
              have smaller : rest.length ≤ fuel := by simpa using bounded
              simpa [prefixes, recognized] using ih (item :: reversed) rest smaller

theorem public_prefixes_source_sound (input : List Byte) :
    ∃ encoded raw body, input = encoded ++ body ∧ PrefixBytes encoded raw ∧
      prefixes input.length [] input = (raw, body) ∧
      (body = [] ∨ ∃ head rest, body = head :: rest ∧ rawPrefix head = none) := by
  obtain ⟨encoded, raw, source, form, order, bounded⟩ := prefixes_sound_consumed input.length [] input
  let body := (prefixes input.length [] input).2
  have shape : prefixes input.length [] input = (raw, body) := by
    apply Prod.ext
    · simpa using order
    · rfl
  exact ⟨encoded, raw, body, source, form, shape,
    prefixes_stops_at_nonprefix input.length [] input (Nat.le_refl _)⟩

/-- An unbounded scan stops because the body is empty, its next byte is
not a prefix, or exactly all supplied fuel was consumed. The last alternative
uses an exact length equation, not an architectural instruction cap. -/
theorem prefixes_stopped_or_fuel_consumed (fuel : Nat) (reversed : RawPrefixes)
    (input : List Byte) :
    (prefixes fuel reversed input).2 = [] ∨
      (∃ head rest, (prefixes fuel reversed input).2 = head :: rest ∧
        rawPrefix head = none) ∨
      input.length = fuel + (prefixes fuel reversed input).2.length := by
  induction fuel generalizing reversed input with
  | zero => exact Or.inr (Or.inr (by simp [prefixes]))
  | succ fuel ih =>
      cases input with
      | nil => exact Or.inl rfl
      | cons head rest =>
          cases recognized : rawPrefix head with
          | none =>
              exact Or.inr (Or.inl ⟨head, rest, by simp [prefixes, recognized], recognized⟩)
          | some item =>
              rcases ih (item :: reversed) rest with empty | stopped | consumed
              · exact Or.inl (by simpa [prefixes, recognized] using empty)
              · exact Or.inr (Or.inl (by simpa [prefixes, recognized] using stopped))
              · exact Or.inr (Or.inr (by
                  simpa [prefixes, recognized, List.length_cons,
                    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                    using congrArg Nat.succ consumed))

/-- All supplied initial accumulator elements remain before newly consumed
prefixes; the source decomposition proves no dropped/reordered source bytes.
The bound is the actual remaining input length at this scan call. -/
theorem actual_remaining_length_scan (reversed : RawPrefixes) (input : List Byte) :
    ∃ encoded raw body, input = encoded ++ body ∧ PrefixBytes encoded raw ∧
      prefixes input.length reversed input = (reversed.reverse ++ raw, body) ∧
      encoded.length ≤ input.length ∧
      (body = [] ∨ ∃ head rest, body = head :: rest ∧ rawPrefix head = none) := by
  obtain ⟨encoded, raw, source, form, order, bounded⟩ :=
    prefixes_sound_consumed input.length reversed input
  let body := (prefixes input.length reversed input).2
  have shape : prefixes input.length reversed input = (reversed.reverse ++ raw, body) := by
    apply Prod.ext
    · exact order
    · rfl
  exact ⟨encoded, raw, body, source, form, shape, bounded,
    prefixes_stops_at_nonprefix input.length reversed input (Nat.le_refl _)⟩

end SectorLisp.Intel8086.PrefixSourceSoundness

#print axioms SectorLisp.Intel8086.PrefixSourceSoundness.prefixes_sound_consumed
#print axioms SectorLisp.Intel8086.PrefixSourceSoundness.prefixes_stops_at_nonprefix
#print axioms SectorLisp.Intel8086.PrefixSourceSoundness.public_prefixes_source_sound
#print axioms SectorLisp.Intel8086.PrefixSourceSoundness.prefixes_stopped_or_fuel_consumed
#print axioms SectorLisp.Intel8086.PrefixSourceSoundness.actual_remaining_length_scan
