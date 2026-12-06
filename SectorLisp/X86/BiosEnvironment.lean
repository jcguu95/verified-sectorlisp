import SectorLisp.X86.BiosReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- A processed BIOS keystroke. The scan byte is not assumed to be the raw
keyboard hardware scan code, and the ASCII byte need not be printable. -/
structure BiosKey where
  scan : Byte
  ascii : Byte
  deriving DecidableEq, Repr

def BiosKey.word (key : BiosKey) : Word :=
  BitVec.ofNat 16 (key.ascii.toNat+256*key.scan.toNat)

/-- The request made to AH=0Eh. BEL, BS, CR and LF remain request bytes;
their cursor/display effects belong to a separate video-mode interpretation.
The request includes BH/BL even when a particular mode ignores color. -/
structure TeletypeRequest where
  character : Byte
  page : Byte
  color : Byte
  deriving DecidableEq, Repr

def teletypeRequest (st : State) : TeletypeRequest :=
  ⟨readByteReg st .al,readByteReg st .bh,readByteReg st .bl⟩

structure BiosWorld where
  keys : List BiosKey
  teletype : List TeletypeRequest
  deriving DecidableEq, Repr

inductive BiosEvent where
  | keyboard : BiosKey → BiosEvent
  | teletype : TeletypeRequest → BiosEvent
  deriving DecidableEq, Repr

/-- Explicit external firmware service semantics. The queue contains the
processed keys accepted by the chosen AH=00h BIOS, including its filtering of
extended keys. An empty queue supplies no terminating keyboard interaction.

This relation deliberately does not imply any general-register, memory or
saved-FLAGS preservation. Such conditions are separate firmware ABI/frame
obligations, required by the interpreter proof at each call. No firmware
implementation has been verified merely by defining this environment. -/
inductive BiosService (entered exited : State) : BiosWorld → BiosWorld → BiosEvent → Prop where
  | keyboard (world : BiosWorld) (key : BiosKey) (remaining : List BiosKey)
      (available : world.keys = key::remaining)
      (function : readByteReg entered .ah = BitVec.ofNat 8 0)
      (result : exited.regs .ax = key.word) :
      BiosService entered exited world {world with keys := remaining} (.keyboard key)
  | teletype (world : BiosWorld)
      (function : readByteReg entered .ah = BitVec.ofNat 8 0x0e) :
      BiosService entered exited world
        {world with teletype := world.teletype++[teletypeRequest entered]}
        (.teletype (teletypeRequest entered))

/-- The accepted key word survives the actual IRET, since IRET changes SP,
CS, IP and FLAGS but does not assign AX. Its scan/ASCII meaning comes from
the selected BIOS service relation rather than a desired Lisp value. -/
theorem bios_keyboard_iret_result {entered exited : State} {before after : BiosWorld}
    {key : BiosKey} (service : BiosService entered exited before after (.keyboard key)) :
    (iretData exited).regs .ax = key.word := by
  cases service with
  | keyboard world key remaining available function result =>
    simpa [iretData] using result

/-- The service observation records its actual argument bytes and appends
one request. This does not claim a rendered glyph, a preserved AL/BP, or a
particular screen scrolling implementation. -/
theorem bios_teletype_observation {entered exited : State} {before after : BiosWorld}
    {request : TeletypeRequest}
    (service : BiosService entered exited before after (.teletype request)) :
    request = teletypeRequest entered ∧ after.keys = before.keys ∧
      after.teletype = before.teletype++[request] := by
  cases service
  exact ⟨rfl,rfl,rfl⟩

/-- A firmware keyboard service plus preservation of the real return bytes
yields the caller's actual next IP and the processed key word. The theorem
retains the independent ABI hypotheses; it does not assume a Lisp result or
that the BIOS handler executes in the interpreter's CS. -/
theorem bios_keyboard_return {st exited : State} {before after : BiosWorld}
    {key : BiosKey} (layout : InterruptLayout st) (length : Nat) (image : Word)
    (frame : BiosReturnFrame (interruptData st (BitVec.ofNat 8 0x16) length image) exited)
    (service : BiosService (interruptData st (BitVec.ofNat 8 0x16) length image)
      exited before after (.keyboard key)) :
    (iretData exited).ip = st.ip+BitVec.ofNat 16 length ∧
    (iretData exited).segments .cs = st.segments .cs ∧
    (iretData exited).regs .sp = st.regs .sp ∧
    (iretData exited).regs .ax = key.word := by
  have returned := bios_iret_return layout (BitVec.ofNat 8 0x16) length image frame
  exact ⟨returned.1,returned.2.1,returned.2.2.1,bios_keyboard_iret_result service⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_keyboard_iret_result
#print axioms SectorLisp.X86.bios_teletype_observation
#print axioms SectorLisp.X86.bios_keyboard_return
