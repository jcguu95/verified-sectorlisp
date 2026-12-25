import SlispCompiler.Correctness.FullImageFreshTripleRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageReadFirst (first : Bool) : List PrefetchBus.Event → List PrefetchBus.Event
  | [] => []
  | .bus beat :: rest => .bus beat :: fullImageReadFirst first rest
  | .consumed _ value :: rest => .consumed first value :: rest

theorem fullImageReadFirst_bus (first : Bool) (beats : List BusAccess.Beat)
    (events : List PrefetchBus.Event) :
    fullImageReadFirst first (beats.map PrefetchBus.Event.bus ++ events) =
      beats.map PrefetchBus.Event.bus ++ fullImageReadFirst first events := by
  induction beats with
  | nil => rfl
  | cons beat rest ih => simp only [List.map_cons,List.cons_append,fullImageReadFirst,ih]

/-- Changing the status latch preserves every queued byte and actual response. -/
theorem fullImage_read_operation {World : Type} {platform : OperandBus.Platform World}
    {start : Bool} {before after : Machine} {world afterWorld : World}
    {events : List PrefetchBus.Event} {bytes : List Byte}
    (read : PrefetchBus.ReadBytes platform start before world events bytes after afterWorld)
    (operation : QueueOperation) :
    ∃ final, PrefetchBus.ReadBytes platform start {before with queueOperation := operation} world
      events bytes final afterWorld ∧ final.arch = after.arch ∧
      final.prefetch = after.prefetch ∧ final.busOwner = after.busOwner := by
  cases read with
  | done =>
      exact ⟨{before with queueOperation := operation},PrefetchBus.ReadBytes.done start _ _,rfl,rfl,rfl⟩
  | fetch start before middle after world middleWorld afterWorld beats events bytes fetch rest =>
      have fetch' : PrefetchBus.Fetch platform {before with queueOperation := operation}
          world beats middle middleWorld := by
        cases fetch with
        | word world value owner aligned capacity response =>
            exact PrefetchBus.Fetch.word _ _ _ _ owner aligned capacity response
        | initialOdd world value owner odd empty response =>
            exact PrefetchBus.Fetch.initialOdd _ _ _ _ owner odd empty response
      exact ⟨after,PrefetchBus.ReadBytes.fetch start _ _ _ _ _ _ _ _ _ fetch' rest,rfl,rfl,rfl⟩
  | consume start before after world afterWorld value tail bytes events head rest =>
      exact ⟨after,PrefetchBus.ReadBytes.consume start _ _ _ _ _ _ _ _ head rest,rfl,rfl,rfl⟩

/-- Only the first consumption changes its queue-status tag. The actual
fetches and their RAM responses are retained verbatim. -/
theorem fullImage_read_reflag {World : Type} {platform : OperandBus.Platform World}
    {start : Bool} {before after : Machine} {world afterWorld : World}
    {events : List PrefetchBus.Event} {bytes : List Byte}
    (read : PrefetchBus.ReadBytes platform start before world events bytes after afterWorld)
    (first : Bool) :
    ∃ final, PrefetchBus.ReadBytes platform first before world
      (fullImageReadFirst first events) bytes final afterWorld ∧
      final.arch = after.arch ∧ final.prefetch = after.prefetch ∧
      final.busOwner = after.busOwner := by
  induction read with
  | done start machine world => exact ⟨machine,PrefetchBus.ReadBytes.done first _ _,rfl,rfl,rfl⟩
  | fetch start before middle after world middleWorld afterWorld beats events bytes fetch rest ih =>
      obtain ⟨final,read,arch,queue,owner⟩ := ih
      refine ⟨final,?_,arch,queue,owner⟩
      rw [fullImageReadFirst_bus]
      exact PrefetchBus.ReadBytes.fetch first _ _ _ _ _ _ _ _ _ fetch read
  | consume start before after world afterWorld value tail bytes events head rest ih =>
      obtain ⟨final,read,arch,queue,owner⟩ :=
        fullImage_read_operation rest (PrefetchBus.consumeOperation first)
      exact ⟨final,PrefetchBus.ReadBytes.consume first _ _ _ _ _ _ _ _ head read,arch,queue,owner⟩

/-- Compose real input streams without replaying or reconstructing any response. -/
theorem fullImage_read_append {World : Type} {platform : OperandBus.Platform World}
    {first : Bool} {before middle after : Machine} {world middleWorld afterWorld : World}
    {events restEvents : List PrefetchBus.Event} {bytes restBytes : List Byte}
    (read : PrefetchBus.ReadBytes platform first before world events bytes middle middleWorld)
    (rest : PrefetchBus.ReadBytes platform (if bytes = [] then first else false) middle middleWorld restEvents restBytes after afterWorld) :
    PrefetchBus.ReadBytes platform first before world (events ++ restEvents)
      (bytes ++ restBytes) after afterWorld := by
  induction read with
  | done => simpa only [ite_true,List.nil_append] using rest
  | fetch first before middle after world middleWorld afterWorld beats events bytes fetch read ih =>
      simpa only [List.append_assoc] using
        PrefetchBus.ReadBytes.fetch first _ _ _ _ _ _ _ _ _ fetch (ih rest)
  | consume first before after world afterWorld value tail bytes events head read ih =>
      exact PrefetchBus.ReadBytes.consume first _ _ _ _ _ _ _ _ head (ih (by simpa only [List.cons_ne_nil,ite_false,ite_self] using rest))

theorem fullImage_even_triple_read (firstFlag : Bool) (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned0 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true)
    (aligned1 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform firstFlag machine machine.arch.memory
      (fullImageReadFirst firstFlag (fullImageFreshTripleEvents machine cursor))
      [BusAccess.lowByte (fullImageFreshTripleWord machine cursor),
       BusAccess.highByte (fullImageFreshTripleWord machine cursor),
       BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+2))]
      (fullImageFreshTripleConsumed machine cursor) machine.arch.memory := by
  let first := fullImageFreshTripleWord machine cursor
  let second := fullImageFreshTripleWord machine (cursor+2)
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory first
  let middle := Prefetch.consume
    (Prefetch.consume fetched [BusAccess.highByte first] (PrefetchBus.consumeOperation firstFlag)) [] .subsequentByte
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
  exact PrefetchBus.ReadBytes.fetch firstFlag machine fetched _ _ _ _ _ _ _ fetch0
    (PrefetchBus.ReadBytes.consume firstFlag fetched _ _ _ (BusAccess.lowByte first) [BusAccess.highByte first] _ _
      (by simp [fetched,PrefetchBus.appendWord,fresh])
      (PrefetchBus.ReadBytes.consume false _ _ _ _ (BusAccess.highByte first) [] _ _ rfl
        (PrefetchBus.ReadBytes.fetch false middle finalFetched _ _ _ _ _ _ _ fetch1
          (PrefetchBus.ReadBytes.consume false finalFetched _ _ _ (BusAccess.lowByte second)
            [BusAccess.highByte second] [] []
            (by simp [finalFetched,PrefetchBus.appendWord,middle,Prefetch.consume])
            (PrefetchBus.ReadBytes.done false _ _)))))


def fullImageFreshFourEvenConsumed (machine : Machine) (cursor : Word) : Machine :=
  { machine with prefetch := { bytes := [], nextOffset := cursor+2+2 }, queueOperation := .subsequentByte }

def fullImageFreshFourEvenEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine cursor ++
    [.consumed false (BusAccess.highByte (fullImageFreshTripleWord machine (cursor+2)))]

theorem fullImage_fresh_four_even_read (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned0 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true)
    (aligned1 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+2))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshFourEvenEvents machine cursor)
      [BusAccess.lowByte (fullImageFreshTripleWord machine cursor),
       BusAccess.highByte (fullImageFreshTripleWord machine cursor),
       BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+2)),
       BusAccess.highByte (fullImageFreshTripleWord machine (cursor+2))]
      (fullImageFreshFourEvenConsumed machine cursor) machine.arch.memory := by
  have initial := fullImage_fresh_triple_read machine cursor fresh next owner aligned0 aligned1
  have last : PrefetchBus.ReadBytes OperandBus.ramPlatform false
      (fullImageFreshTripleConsumed machine cursor) machine.arch.memory
      [.consumed false (BusAccess.highByte (fullImageFreshTripleWord machine (cursor+2)))]
      [BusAccess.highByte (fullImageFreshTripleWord machine (cursor+2))]
      (fullImageFreshFourEvenConsumed machine cursor) machine.arch.memory :=
    PrefetchBus.ReadBytes.consume false _ _ _ _ _ [] [] [] rfl
      (PrefetchBus.ReadBytes.done false _ _)
  exact fullImage_read_append initial last

def fullImageFreshFourOddByte (machine : Machine) (cursor : Word) : Byte :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)

def fullImageFreshFourOddConsumed (machine : Machine) (cursor : Word) : Machine :=
  { machine with prefetch := {
      bytes := [BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1+2))]
      nextOffset := cursor+1+2+2 }, queueOperation := .subsequentByte }

def fullImageFreshFourOddEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  [.bus (.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))
      (fullImageFreshFourOddByte machine cursor)),
   .consumed true (fullImageFreshFourOddByte machine cursor)] ++
    fullImageReadFirst false (fullImageFreshTripleEvents machine (cursor+1))

/-- Odd entry fetches one actual byte, then two aligned words. The following
instruction opcode remains in the queue, with its RAM-fetch provenance. -/
theorem fullImage_fresh_four_odd_read (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (odd : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = false)
    (aligned0 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1))).aligned = true)
    (aligned1 : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1+2))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshFourOddEvents machine cursor)
      [fullImageFreshFourOddByte machine cursor,
       BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1)),
       BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1)),
       BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1+2))]
      (fullImageFreshFourOddConsumed machine cursor) machine.arch.memory := by
  let value := fullImageFreshFourOddByte machine cursor
  let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory value
  let middle := Prefetch.consume fetched [] .firstByte
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) value]
      fetched machine.arch.memory := by
    simpa only [PrefetchBus.target,next] using
      PrefetchBus.Fetch.initialOdd (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory value owner
        (by simpa only [PrefetchBus.target,next] using odd) fresh
        (by simpa only [value,fullImageFreshFourOddByte,PrefetchBus.target,next,
          OperandBus.ramPlatform,BusAccess.ramInterface] using
          (BusAccess.RamStep.readByte machine.arch.memory
            (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)))
  have initial : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      [.bus (.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) value),
       .consumed true value] [value] middle machine.arch.memory :=
    PrefetchBus.ReadBytes.fetch true _ _ _ _ _ _ _ _ _ fetch
      (PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] []
        (by simp [fetched,PrefetchBus.appendOddByte,fresh])
        (PrefetchBus.ReadBytes.done false _ _))
  have middleNext : middle.prefetch.nextOffset = cursor+1 := by
    simp [middle,fetched,Prefetch.consume,PrefetchBus.appendOddByte,next]
  have rest := fullImage_even_triple_read false middle (cursor+1) rfl middleNext owner aligned0 aligned1
  have final : fullImageFreshTripleConsumed middle (cursor+1) =
      fullImageFreshFourOddConsumed machine cursor := by
    simp [fullImageFreshTripleConsumed,fullImageFreshFourOddConsumed,middle,fetched,
      fullImageFreshTripleWord,Prefetch.consume,PrefetchBus.appendOddByte,OperandBus.refresh,
      OperandBus.ramPlatform]
  rw [final] at rest
  exact fullImage_read_append initial rest

end SlispCompiler.Correctness
