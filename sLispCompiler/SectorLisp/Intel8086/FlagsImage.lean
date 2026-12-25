import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace FlagsImage

/-- Intel1979 Figure2-9 defines these nine architectural flags. The other
FLAGS-image bits are a separate explicit choice; this module does not assign
them values from a later x86 manual. -/
def decode (image : Word) : Flags :=
  { carry := image.getLsbD 0
    parity := image.getLsbD 2
    auxiliary := image.getLsbD 4
    zero := image.getLsbD 6
    sign := image.getLsbD 7
    overflow := image.getLsbD 11
    direction := image.getLsbD 10
    interrupt := image.getLsbD 9
    trap := image.getLsbD 8 }

def Encodes (flags : Flags) (image : Word) : Prop := decode image = flags

def bitValue (flag : Bool) (index : Nat) : Nat := if flag then 2^index else 0

def definedImage (flags : Flags) : Word := BitVec.ofNat 16
  (bitValue flags.carry 0 + bitValue flags.parity 2 +
   bitValue flags.auxiliary 4 + bitValue flags.zero 6 +
   bitValue flags.sign 7 + bitValue flags.trap 8 +
   bitValue flags.interrupt 9 + bitValue flags.direction 10 +
   bitValue flags.overflow 11)

/-- Only bits outside the nine defined flags are selected by reservedImage.
Reserved-bit documentary coverage remains an explicit source-review item. -/
def encode (flags : Flags) (reservedImage : Word) : Word :=
  definedImage flags ||| (reservedImage &&& BitVec.ofNat 16 0xf02a)

theorem encodes_trap {flags : Flags} {image : Word} (valid : Encodes flags image) :
    image.getLsbD 8 = flags.trap := by
  exact congrArg (fun value : Flags => value.trap) valid

theorem encodes_interrupt {flags : Flags} {image : Word} (valid : Encodes flags image) :
    image.getLsbD 9 = flags.interrupt := by
  exact congrArg (fun value : Flags => value.interrupt) valid

theorem decoded_zero : decode 0 = clearedFlags := rfl

end FlagsImage
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FlagsImage.encodes_trap
#print axioms SectorLisp.Intel8086.FlagsImage.encodes_interrupt
#print axioms SectorLisp.Intel8086.FlagsImage.decoded_zero
