import SectorLisp.Intel8086.Decode

/- Intel1979 Figure4-21 printed4-37/PDF276; visually checked source.
This is a parser stream theorem for the whole seven-instruction /16-byte
loop, including arbitrary trailing bytes. It makes no clock/bus assertion. -/
namespace SectorLisp.Intel8086.ManualFigure421

def code : List Byte := [184, 2, 248, 80, 139, 203, 139, 209, 3, 4, 129, 198, 134, 128, 235, 240]

def instructions : List Instruction := [
  .mov .word (.reg .ax) (.immediate 0xf802),
  .push (.reg .ax),
  .mov .word (.reg .cx) (.operand (.reg .bx)),
  .mov .word (.reg .dx) (.operand (.reg .cx)),
  .alu .add .word (.reg .ax) (.operand (.mem ⟨.si, 0, .none⟩)),
  .alu .add .word (.reg .si) (.immediate 0x8086),
  .jumpNear (.relative 65520)]

def result (input remaining : List Byte) (instruction : Instruction)
    (valid : instruction.WellFormed) : Decoded :=
  { rawPrefixes := [], prefixAssessment := .none, instruction := instruction,
    formValid := valid, length := input.length - remaining.length, remaining := remaining }

/- Indexed stream relation uses actual public decode successes and actual
remaining suffixes; it cannot skip bytes or substitute an expected endpoint. -/
inductive Decodes : List Byte → List Instruction → List Nat → List Byte → Prop
  | done (remaining : List Byte) : Decodes remaining [] [] remaining
  | next {input final : List Byte} {decoded : Decoded}
      {instructions : List Instruction} {lengths : List Nat}
      (parsed : decode input = .ok decoded)
      (rest : Decodes decoded.remaining instructions lengths final) :
      Decodes input (decoded.instruction :: instructions) (decoded.length :: lengths) final

theorem step1 (suffix : List Byte) :
    decode ([184, 2, 248] ++ suffix) = .ok
      (result ([184, 2, 248] ++ suffix) suffix (.mov .word (.reg .ax) (.immediate 0xf802)) (by rfl)) := by
  rfl

theorem step2 (suffix : List Byte) :
    decode ([80] ++ suffix) = .ok
      (result ([80] ++ suffix) suffix (.push (.reg .ax)) (by rfl)) := by
  rfl

theorem step3 (suffix : List Byte) :
    decode ([139, 203] ++ suffix) = .ok
      (result ([139, 203] ++ suffix) suffix (.mov .word (.reg .cx) (.operand (.reg .bx))) (by rfl)) := by
  rfl

theorem step4 (suffix : List Byte) :
    decode ([139, 209] ++ suffix) = .ok
      (result ([139, 209] ++ suffix) suffix (.mov .word (.reg .dx) (.operand (.reg .cx))) (by rfl)) := by
  rfl

theorem step5 (suffix : List Byte) :
    decode ([3, 4] ++ suffix) = .ok
      (result ([3, 4] ++ suffix) suffix (.alu .add .word (.reg .ax) (.operand (.mem ⟨.si, 0, .none⟩))) (by rfl)) := by
  rfl

theorem step6 (suffix : List Byte) :
    decode ([129, 198, 134, 128] ++ suffix) = .ok
      (result ([129, 198, 134, 128] ++ suffix) suffix (.alu .add .word (.reg .si) (.immediate 0x8086)) (by rfl)) := by
  rfl

theorem step7 (suffix : List Byte) :
    decode ([235, 240] ++ suffix) = .ok
      (result ([235, 240] ++ suffix) suffix (.jumpNear (.relative 65520)) (by rfl)) := by
  rfl

theorem whole_sequence_suffix (suffix : List Byte) :
    Decodes (code ++ suffix) instructions [3, 1, 2, 2, 2, 4, 2] suffix := by
  let tail1 : List Byte := [80, 139, 203, 139, 209, 3, 4, 129, 198, 134, 128, 235, 240] ++ suffix
  have parsed1 := step1 tail1
  let tail2 : List Byte := [139, 203, 139, 209, 3, 4, 129, 198, 134, 128, 235, 240] ++ suffix
  have parsed2 := step2 tail2
  let tail3 : List Byte := [139, 209, 3, 4, 129, 198, 134, 128, 235, 240] ++ suffix
  have parsed3 := step3 tail3
  let tail4 : List Byte := [3, 4, 129, 198, 134, 128, 235, 240] ++ suffix
  have parsed4 := step4 tail4
  let tail5 : List Byte := [129, 198, 134, 128, 235, 240] ++ suffix
  have parsed5 := step5 tail5
  let tail6 : List Byte := [235, 240] ++ suffix
  have parsed6 := step6 tail6
  let tail7 : List Byte := [] ++ suffix
  have parsed7 := step7 tail7
  have chain := Decodes.next parsed1
    (Decodes.next parsed2 (Decodes.next parsed3 (Decodes.next parsed4
      (Decodes.next parsed5 (Decodes.next parsed6
        (Decodes.next parsed7 (Decodes.done suffix)))))))
  have lastLength : suffix.length + 1 + 1 - suffix.length = 2 := by omega
  simpa [code, instructions, result, tail1, tail2, tail3, tail4, tail5, tail6, tail7,
    List.length_append, lastLength] using chain

theorem whole_sequence_exact :
    Decodes code instructions [3, 1, 2, 2, 2, 4, 2] [] := by
  simpa using whole_sequence_suffix []

theorem sixteen_bytes : code.length = 16 := rfl

theorem seven_instructions : instructions.length = 7 := rfl

theorem actual_suffix_lengths (suffix : List Byte) :
    [3, 1, 2, 2, 2, 4, 2].sum = (code ++ suffix).length - suffix.length := by
  simp [code, List.length_append] <;> omega

/- EBF0 encodes -16 relative to the next IP. Figure prints JMP $-14:
its opcode begins at byte14, and nextIP at byte16. This modular equation
is an address fact, not a machine-execution/queue/clock theorem. -/
theorem loop_target (start : Word) : start + 16 + (65520 : Word) = start := by
  bv_decide

end SectorLisp.Intel8086.ManualFigure421

#print axioms SectorLisp.Intel8086.ManualFigure421.whole_sequence_suffix
#print axioms SectorLisp.Intel8086.ManualFigure421.whole_sequence_exact
#print axioms SectorLisp.Intel8086.ManualFigure421.loop_target
