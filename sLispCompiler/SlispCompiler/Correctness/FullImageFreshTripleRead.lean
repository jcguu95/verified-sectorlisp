import SlispCompiler.Correctness.FullImageGcCallerEventRefinement

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshTripleWord (machine : Machine) (cursor : Word) : Word :=
  SectorLisp.X86.read16 machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)

def fullImageFreshTripleConsumed (machine : Machine) (cursor : Word) : Machine :=
  { machine with prefetch := {
      bytes := [BusAccess.highByte (fullImageFreshTripleWord machine (cursor+2))]
      nextOffset := cursor+2+2 }, queueOperation := .subsequentByte }

def fullImageFreshTripleEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))
      (fullImageFreshTripleWord machine cursor)),
   .consumed true (BusAccess.lowByte (fullImageFreshTripleWord machine cursor)),
   .consumed false (BusAccess.highByte (fullImageFreshTripleWord machine cursor)),
   .bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2)))
      (fullImageFreshTripleWord machine (cursor+2))),
   .consumed false (BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+2)))]

/-- A fresh three-byte stream uses two actual RAM word refills and retains
the second high byte. No queued byte or expected RAM response is a premise. -/
theorem fullImage_fresh_triple_read (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned0 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true)
    (aligned1 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshTripleEvents machine cursor)
      [BusAccess.lowByte (fullImageFreshTripleWord machine cursor),
       BusAccess.highByte (fullImageFreshTripleWord machine cursor),
       BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+2))]
      (fullImageFreshTripleConsumed machine cursor) machine.arch.memory := by
  let first := fullImageFreshTripleWord machine cursor
  let second := fullImageFreshTripleWord machine (cursor+2)
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory first
  let middle := Prefetch.consume
    (Prefetch.consume fetched [BusAccess.highByte first] .firstByte) [] .subsequentByte
  let finalFetched := PrefetchBus.appendWord OperandBus.ramPlatform middle machine.arch.memory second
  have fetch0 : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) first]
      fetched machine.arch.memory := by
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory first owner
        (by simpa only [PrefetchBus.target,next] using aligned0)
        (by simp [fresh])
        (by simpa only [first,fullImageFreshTripleWord,PrefetchBus.target,next,
          OperandBus.ramPlatform,BusAccess.ramInterface] using
          (BusAccess.RamStep.readWord machine.arch.memory
            (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))))
  have middleNext : middle.prefetch.nextOffset = cursor+2 := by
    simp [middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next]
  have middleSegments : middle.arch.segments = machine.arch.segments := rfl
  have fetch1 : PrefetchBus.Fetch OperandBus.ramPlatform middle machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2))) second]
      finalFetched machine.arch.memory := by
    simpa only [PrefetchBus.target,middleNext,middleSegments] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) middle machine.arch.memory
        machine.arch.memory second owner
        (by simpa only [PrefetchBus.target,middleNext,middleSegments] using aligned1)
        (by simp [middle,Prefetch.consume])
        (by simpa only [second,fullImageFreshTripleWord,PrefetchBus.target,middleNext,middleSegments,
          OperandBus.ramPlatform,BusAccess.ramInterface] using
          (BusAccess.RamStep.readWord machine.arch.memory
            (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2)))))
  have final : Prefetch.consume finalFetched [BusAccess.highByte second] .subsequentByte =
      fullImageFreshTripleConsumed machine cursor := by
    simp [finalFetched,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,
      OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshTripleConsumed,next,second]
  rw [← final]
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ _ _ _ _ _ _ fetch0
    (PrefetchBus.ReadBytes.consume true fetched _ _ _ (BusAccess.lowByte first) [BusAccess.highByte first] _ _
      (by simp [fetched,PrefetchBus.appendWord,fresh])
      (PrefetchBus.ReadBytes.consume false _ _ _ _ (BusAccess.highByte first) [] _ _ rfl
        (PrefetchBus.ReadBytes.fetch false middle finalFetched _ _ _ _ _ _ _ fetch1
          (PrefetchBus.ReadBytes.consume false finalFetched _ _ _ (BusAccess.lowByte second)
            [BusAccess.highByte second] [] []
            (by simp [finalFetched,PrefetchBus.appendWord,middle,Prefetch.consume])
            (PrefetchBus.ReadBytes.done false _ _)))))

theorem fullImageRam_read16_highByte (memory : Memory) (address : Address) :
    BusAccess.highByte (SectorLisp.X86.read16 memory address) = memory (address+1) := by
  apply BitVec.eq_of_toNat_eq
  have low := (memory address).isLt
  have high := (memory (address+1)).isLt
  simp only [BusAccess.highByte,SectorLisp.X86.read16,BitVec.toNat_ofNat]
  omega

theorem fullImageWord_bytes_reconstruct (value : Word) :
    BitVec.ofNat 16 ((BusAccess.lowByte value).toNat+256*(BusAccess.highByte value).toNat) = value := by
  apply BitVec.eq_of_toNat_eq
  have bound := value.isLt
  simp only [BusAccess.lowByte,BusAccess.highByte,BitVec.toNat_ofNat]
  omega

end SlispCompiler.Correctness
