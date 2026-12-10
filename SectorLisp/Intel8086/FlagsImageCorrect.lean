import SectorLisp.Intel8086.FlagsImage

namespace SectorLisp.Intel8086.FlagsImage

/-- Every nine-flag architectural state has a concrete FLAGS image. This is
an encoding fact, independent of the manual's unassigned reserved-bit values. -/
theorem decode_definedImage (flags : Flags) : decode (definedImage flags) = flags := by
  rcases flags with ⟨carry, parity, auxiliary, zero, sign, overflow, direction, interrupt, trap⟩
  cases carry <;> cases parity <;> cases auxiliary <;> cases zero <;> cases sign <;>
    cases overflow <;> cases direction <;> cases interrupt <;> cases trap <;> rfl

theorem decode_encode (flags : Flags) (reservedImage : Word) :
    decode (encode flags reservedImage) = flags := by
  simpa [decode, encode] using decode_definedImage flags

theorem encodes_exists (flags : Flags) : ∃ image, Encodes flags image :=
  ⟨definedImage flags, decode_definedImage flags⟩

end SectorLisp.Intel8086.FlagsImage

#print axioms SectorLisp.Intel8086.FlagsImage.decode_definedImage
#print axioms SectorLisp.Intel8086.FlagsImage.decode_encode
#print axioms SectorLisp.Intel8086.FlagsImage.encodes_exists
