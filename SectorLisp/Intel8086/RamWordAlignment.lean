import SectorLisp.Intel8086.OperandBus

namespace SectorLisp.Intel8086.RamWordAlignment

open BusAccess

/-- Intel1979 printed2-15/PDF38: alignment is transparent apart from cost.
The target is an explicit linear 20-bit memory address. This does not decide
how a logical segment:FFFF word should cross a segment boundary. Address+1
uses the existing 20-bit physical-address policy, including its bus wrap.
Only actual ramPlatform is used; no arbitrary MMIO Interface assumption. -/
def readBeats (memory : Memory) (address : Address) : List Beat :=
  if (Target.memory address).aligned = true then
    [.readAlignedWord (.memory address) (SectorLisp.X86.read16 memory address)]
  else
    [.readByte (.memory address) (memory address),
      .readByte (.memory (address + 1)) (memory (address + 1))]

def writeBeats (address : Address) (value : Word) : List Beat :=
  if (Target.memory address).aligned = true then
    [.writeAlignedWord (.memory address) value]
  else
    [.writeByte (.memory address) (lowByte value),
      .writeByte (.memory (address + 1)) (highByte value)]

/-- Universal inversion of the actual word-read relation. Even and odd cases
produce the SAME linear-address RAM word, not an expected-value callback. -/
theorem every_actual_read {before after : Memory} {address : Address}
    {value : Word} {beats : List Beat}
    (read : ReadWord OperandBus.ramPlatform.bus before (.memory address)
      value beats after) :
    after = before ∧ value = SectorLisp.X86.read16 before address ∧
      beats = readBeats before address := by
  cases read with
  | aligned before after value even response =>
      cases response
      exact ⟨rfl, rfl, by simp [readBeats, even]⟩
  | odd before middle after low high unaligned first second =>
      cases first
      cases second
      exact ⟨rfl, rfl, by simp [readBeats, unaligned, Target.next]⟩

/-- Universal inversion of the actual word-write relation. Both layouts yield
exactly the same two little-endian RAM updates. No coherence axiom is added. -/
theorem every_actual_write {before after : Memory} {address : Address}
    {value : Word} {beats : List Beat}
    (write : WriteWord OperandBus.ramPlatform.bus before (.memory address)
      value beats after) :
    after = SectorLisp.X86.write16 before address value ∧
      beats = writeBeats address value := by
  cases write with
  | aligned before after value even response =>
      cases response
      exact ⟨rfl, by simp [writeBeats, even]⟩
  | odd before middle after value unaligned first second =>
      cases first
      cases second
      exact ⟨rfl, by simp [writeBeats, unaligned, Target.next]⟩

/-- Existence is independent of any oracle: actual RAM response rules supply
both layouts for every chosen linear address. -/
theorem actual_read_exists (memory : Memory) (address : Address) :
    ReadWord OperandBus.ramPlatform.bus memory (.memory address)
      (SectorLisp.X86.read16 memory address) (readBeats memory address) memory := by
  by_cases even : (Target.memory address).aligned = true
  · simpa [readBeats, even] using
      ReadWord.aligned (interface := OperandBus.ramPlatform.bus) memory memory (.memory address)
        (SectorLisp.X86.read16 memory address) even (RamStep.readWord memory address)
  · have odd : (Target.memory address).aligned = false := by
      cases h : (Target.memory address).aligned <;> simp_all
    simpa [readBeats, odd, SectorLisp.X86.read16, joinBytes, Target.next] using
      ReadWord.odd (interface := OperandBus.ramPlatform.bus) memory memory memory (.memory address)
        (memory address) (memory (address + 1)) odd
        (RamStep.readByte memory address) (RamStep.readByte memory (address + 1))

theorem actual_write_exists (memory : Memory) (address : Address) (value : Word) :
    WriteWord OperandBus.ramPlatform.bus memory (.memory address) value
      (writeBeats address value) (SectorLisp.X86.write16 memory address value) := by
  by_cases even : (Target.memory address).aligned = true
  · simpa [writeBeats, even] using
      WriteWord.aligned (interface := OperandBus.ramPlatform.bus) memory (SectorLisp.X86.write16 memory address value)
        (.memory address) value even (RamStep.writeWord memory address value)
  · have odd : (Target.memory address).aligned = false := by
      cases h : (Target.memory address).aligned <;> simp_all
    simpa [writeBeats, odd, SectorLisp.X86.write16, lowByte, highByte, Target.next] using
      WriteWord.odd (interface := OperandBus.ramPlatform.bus) memory
        (SectorLisp.X86.storeByte memory address (lowByte value))
        (SectorLisp.X86.storeByte
          (SectorLisp.X86.storeByte memory address (lowByte value))
          (address + 1) (highByte value))
        (.memory address) value odd
        (RamStep.writeByte memory address (lowByte value))
        (RamStep.writeByte
          (SectorLisp.X86.storeByte memory address (lowByte value))
          (address + 1) (highByte value))

/-- Any actual read result is exactly the low/high RAM projection. -/
theorem actual_read_low_high_projection {before after : Memory}
    {address : Address} {value : Word} {beats : List Beat}
    (read : ReadWord OperandBus.ramPlatform.bus before (.memory address)
      value beats after) :
    value = joinBytes (before address) (before (address + 1)) :=
  (every_actual_read read).2.1

/-- Both actual write layouts update precisely the same RAM addresses and
preserve all other bytes, expressed without hiding an address-alias premise. -/
theorem actual_write_pointwise_projection {before after : Memory}
    {address : Address} {value : Word} {beats : List Beat}
    (write : WriteWord OperandBus.ramPlatform.bus before (.memory address)
      value beats after) (p : Address) :
    after p = if p = address + 1 then highByte value
      else if p = address then lowByte value else before p := by
  rw [(every_actual_write write).1]
  rfl

/-- Any two actual executions of the same RAM read have identical results. -/
theorem actual_reads_agree {before after₁ after₂ : Memory} {address : Address}
    {value₁ value₂ : Word} {beats₁ beats₂ : List Beat}
    (first : ReadWord OperandBus.ramPlatform.bus before (.memory address)
      value₁ beats₁ after₁)
    (second : ReadWord OperandBus.ramPlatform.bus before (.memory address)
      value₂ beats₂ after₂) : value₁ = value₂ ∧ after₁ = after₂ := by
  exact ⟨(every_actual_read first).2.1.trans (every_actual_read second).2.1.symm,
    (every_actual_read first).1.trans (every_actual_read second).1.symm⟩

theorem actual_writes_agree {before after₁ after₂ : Memory} {address : Address}
    {value : Word} {beats₁ beats₂ : List Beat}
    (first : WriteWord OperandBus.ramPlatform.bus before (.memory address)
      value beats₁ after₁)
    (second : WriteWord OperandBus.ramPlatform.bus before (.memory address)
      value beats₂ after₂) : after₁ = after₂ :=
  (every_actual_write first).1.trans (every_actual_write second).1.symm

theorem even_read_one_beat (memory : Memory) (address : Address)
    (even : (Target.memory address).aligned = true) :
    (readBeats memory address).length = 1 := by simp [readBeats, even]

theorem odd_read_two_beats (memory : Memory) (address : Address)
    (odd : (Target.memory address).aligned = false) :
    (readBeats memory address).length = 2 := by simp [readBeats, odd]

theorem even_write_one_beat (address : Address) (value : Word)
    (even : (Target.memory address).aligned = true) :
    (writeBeats address value).length = 1 := by simp [writeBeats, even]

theorem odd_write_two_beats (address : Address) (value : Word)
    (odd : (Target.memory address).aligned = false) :
    (writeBeats address value).length = 2 := by simp [writeBeats, odd]

end SectorLisp.Intel8086.RamWordAlignment

#print axioms SectorLisp.Intel8086.RamWordAlignment.every_actual_read
#print axioms SectorLisp.Intel8086.RamWordAlignment.every_actual_write
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_read_exists
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_write_exists
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_read_low_high_projection
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_write_pointwise_projection
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_reads_agree
#print axioms SectorLisp.Intel8086.RamWordAlignment.actual_writes_agree
#print axioms SectorLisp.Intel8086.RamWordAlignment.even_read_one_beat
#print axioms SectorLisp.Intel8086.RamWordAlignment.odd_read_two_beats
#print axioms SectorLisp.Intel8086.RamWordAlignment.even_write_one_beat
#print axioms SectorLisp.Intel8086.RamWordAlignment.odd_write_two_beats
