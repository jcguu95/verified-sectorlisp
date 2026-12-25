import SlispCompiler.Correctness.FullImageAssemblerLiteralWindow
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- A checked consecutive block of literal instructions emits exactly their
concatenated bytes. Uniform in block length and arbitrary surrounding assembly. -/
theorem assemble_literal_block_occurrence_bytes {layout : Layout} {items before after : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {literals : List (List Nat)}
    (shape : items=before++literals.map Asm.bytes++after) (assembled : assemble layout items external=.ok (bytes,labels)) :
    (bytes.drop ((before.map Asm.size).sum)).take literals.flatten.length=literals.flatten.map (BitVec.ofNat 8) := by
  induction literals generalizing before with
  | nil => simp
  | cons literal literals ih =>
    have firstShape : items=before++.bytes literal::(literals.map Asm.bytes++after) := by
      simpa [List.append_assoc] using shape
    have first := assemble_literal_occurrence_bytes firstShape assembled
    have nextShape : items=(before++[Asm.bytes literal])++literals.map Asm.bytes++after := by
      simpa [List.append_assoc] using shape
    have next := ih nextShape
    have size : ((before++[Asm.bytes literal]).map Asm.size).sum=(before.map Asm.size).sum+literal.length := by simp [Asm.size]
    rw [size] at next
    change (bytes.drop ((before.map Asm.size).sum)).take (literal++literals.flatten).length=(literal++literals.flatten).map (BitVec.ofNat 8)
    rw [List.length_append,List.take_add,first,List.map_append]
    congr 1
    simpa only [List.drop_drop,Nat.add_comm] using next
end SlispCompiler.Correctness
