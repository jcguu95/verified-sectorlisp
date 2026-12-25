import SlispCompiler.Correctness.FullImageNativeMovSiAxParse

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def FullImageNativeFourBytes (machine : Machine) (site : Nat) (b0 b1 b2 b3 : Byte) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=b0 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=b1 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))=b2 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+3)))=b3

def fullImageNativeFourConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageFreshFourOddConsumed machine (BitVec.ofNat 16 site)
  else if site%2=0 then fullImageFreshFourEvenConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshFourOddConsumed machine (BitVec.ofNat 16 site)

def fullImageNativeFourEvents (queued : Bool) (machine : Machine) (site : Nat) (opcode : Byte) : List PrefetchBus.Event :=
  if queued then [.consumed true opcode]++fullImageReadFirst false (fullImageFreshTripleEvents machine ((BitVec.ofNat 16 site : Word)+1))
  else if site%2=0 then fullImageFreshFourEvenEvents machine (BitVec.ofNat 16 site)
  else fullImageFreshFourOddEvents machine (BitVec.ofNat 16 site)

/-- Retained actual opcode followed by three bytes from two aligned RAM
refills. No read responses or successful instruction history are inputs. -/
theorem fullImage_native_four_queued_read (machine : Machine) (cursor : Word) (opcode : Byte)
    (queue : machine.prefetch.bytes=[opcode]) (next : machine.prefetch.nextOffset=cursor+1)
    (owner : machine.busOwner=.cpu)
    (aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1))).aligned=true)
    (aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1+2))).aligned=true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      ([.consumed true opcode]++fullImageReadFirst false (fullImageFreshTripleEvents machine (cursor+1)))
      [opcode,BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1)),
        BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1)),
        BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1+2))]
      (fullImageFreshFourOddConsumed machine cursor) machine.arch.memory := by
  let middle := Prefetch.consume machine [] .firstByte
  have initial : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      [.consumed true opcode] [opcode] middle machine.arch.memory :=
    PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queue (PrefetchBus.ReadBytes.done false _ _)
  have rest := fullImage_even_triple_read false middle (cursor+1) rfl next owner aligned0 aligned1
  have final : fullImageFreshTripleConsumed middle (cursor+1)=fullImageFreshFourOddConsumed machine cursor := rfl
  rw [final] at rest
  exact fullImage_read_append initial rest

/-- Four-byte reads use actual RAM, retaining the speculative next opcode at
odd entry. All fresh and retained-opcode cases share the canonical state. -/
theorem fullImage_native_four_read (queued : Bool) (machine : Machine) (site : Nat) (b0 b1 b2 b3 : Byte)
    (bytes : FullImageNativeFourBytes machine site b0 b1 b2 b3)
    (fixed : machine.arch.segments .cs=0x2000) (bound : site+4≤65536)
    (queue : machine.prefetch.bytes=if queued then [b0] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageNativeFourEvents queued machine site b0) [b0,b1,b2,b3]
      (fullImageNativeFourConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1,byte2,byte3⟩ := bytes
  have pair0 := fullImageCode_word_bytes machine site fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (site+1) fixed (by omega)
  have pair2 := fullImageCode_word_bytes machine (site+2) fixed (by omega)
  have low0 := pair0.1.trans byte0
  have high0 := pair0.2.trans byte1
  have low1 := pair1.1.trans byte1
  have high1 := pair1.2.trans (by simpa [Nat.add_assoc] using byte2)
  have low2 := pair2.1.trans byte2
  have high2 := pair2.2.trans (by simpa [Nat.add_assoc] using byte3)
  have low3 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+3)))).trans byte3
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+3)))=b3 at low3
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor2 : (BitVec.ofNat 16 site : Word)+2=BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  have cursor3 : (BitVec.ofNat 16 (site+1) : Word)+2=BitVec.ofNat 16 (site+3) := BitVec.ofNat_add_ofNat (site+1) 2
  have alignment (i : Nat) (inside : site+i<65536) :
      (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+i)))).aligned=decide ((site+i)%2=0) :=
    fullImageCode_alignment machine (site+i) fixed inside
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageNativeFourEvents,fullImageNativeFourConsumed,Bool.false_eq_true,ite_false]
    by_cases even : site%2=0
    · simp only [even,ite_true]
      have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=true := by
        simpa only [Nat.add_zero,even,decide_true] using alignment 0 (by omega)
      have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+2))).aligned=true := by
        rw [cursor2,alignment 2 (by omega)];simp [Nat.add_mod,even]
      simpa only [cursor2,low0,high0,low2,high2] using fullImage_fresh_four_even_read machine (BitVec.ofNat 16 site) queue next owner aligned0 aligned1
    · simp only [even,ite_false]
      have odd : site%2=1 := by omega
      have odd0 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=false := by
        rw [show (BitVec.ofNat 16 site : Word)=BitVec.ofNat 16 (site+0) by rfl,alignment 0 (by omega)];simp [odd]
      have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned=true := by
        rw [cursor1,alignment 1 (by omega)];simp [Nat.add_mod,odd]
      have aligned3 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1+2))).aligned=true := by
        rw [cursor1,cursor3,alignment 3 (by omega)];simp [Nat.add_mod,odd]
      simpa only [fullImageFreshFourOddByte,byte0,cursor1,cursor3,low1,high1,low3] using
        fullImage_fresh_four_odd_read machine (BitVec.ofNat 16 site) queue next owner odd0 aligned1 aligned3
  · simp only [ite_true] at queue next
    simp only [fullImageNativeFourEvents,fullImageNativeFourConsumed,ite_true]
    have odd := oddQueued rfl
    have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned=true := by
      rw [cursor1,alignment 1 (by omega)];simp [Nat.add_mod,odd]
    have aligned3 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1+2))).aligned=true := by
      rw [cursor1,cursor3,alignment 3 (by omega)];simp [Nat.add_mod,odd]
    have next1 : machine.prefetch.nextOffset=(BitVec.ofNat 16 site : Word)+1 := next.trans cursor1.symm
    simpa only [cursor1,cursor3,low1,high1,low3] using
      fullImage_native_four_queued_read machine (BitVec.ofNat 16 site) b0 queue next1 owner aligned1 aligned3

end SlispCompiler.Correctness
