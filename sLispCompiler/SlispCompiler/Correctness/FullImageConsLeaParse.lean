import SlispCompiler.Correctness.FullImageGcCallFreshEntry
import SlispCompiler.Correctness.FullRuntimeOriginalWindow

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsLeaDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .lea .cx ⟨.di,4,.byte⟩
  formValid := by decide
  length := 3
  remaining := [] }

def fullImageConsLeaConsumed (machine : Machine) : Machine :=
  { machine with prefetch := { bytes := [0x97], nextOffset := 250 }, queueOperation := .subsequentByte }

def fullImageConsLeaEvents (machine : Machine) : List PrefetchBus.Event :=
  [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 246)) 0x4d8d),
   .consumed true 0x8d,.consumed false 0x4d,
   .bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 248)) 0x9704),
   .consumed false 0x04]

/-- Both code words come from actual compiled RAM. LEA retains the
real raw249 XCHG opcode in its natural queue. -/
theorem fullCompile_cons_lea_fresh_read {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 246)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageConsLeaEvents machine) [0x8d,0x4d,0x04]
      (fullImageConsLeaConsumed machine) machine.arch.memory := by
  have loaded := fullCompile_consTail_originalWindow compiled runtime
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 246) = 0x8d := by simpa [show SectorLisp.X86.binaryByte 246 = 141 by rfl] using loaded 0 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 247) = 0x4d := by simpa [show SectorLisp.X86.binaryByte 247 = 77 by rfl] using loaded 1 (by decide)
  have byte2 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 248) = 0x04 := by simpa [show SectorLisp.X86.binaryByte 248 = 4 by rfl] using loaded 2 (by decide)
  have byte3 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 249) = 0x97 := by simpa [show SectorLisp.X86.binaryByte 249 = 151 by rfl] using loaded 3 (by decide)
  have word0 : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 246) = 0x4d8d := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 246+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 247 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  have word1 : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 248) = 0x9704 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 248+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 249 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte2,byte3]
    rfl
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory 0x4d8d
  let middle := Prefetch.consume (Prefetch.consume fetched [0x4d] .firstByte) [] .subsequentByte
  let finalFetched := PrefetchBus.appendWord OperandBus.ramPlatform middle machine.arch.memory 0x9704
  have fetch0 : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 246)) 0x4d8d]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 246)
    rw [word0] at response
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory 0x4d8d owner
        (by simp [PrefetchBus.target,next,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [fresh])
        (by simpa only [PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have middleNext : middle.prefetch.nextOffset = 248 := by
    simp [middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next]
  have fetch1 : PrefetchBus.Fetch OperandBus.ramPlatform middle machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 248)) 0x9704]
      finalFetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 248)
    rw [word1] at response
    simpa only [PrefetchBus.target,middleNext,
      show middle.arch.segments = machine.arch.segments by rfl] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) middle machine.arch.memory
        machine.arch.memory 0x9704 owner
        (by simp [PrefetchBus.target,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next,
          OperandBus.refresh,OperandBus.ramPlatform,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [middle,Prefetch.consume])
        (by simpa [PrefetchBus.target,middleNext,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next,
          OperandBus.refresh,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have final : Prefetch.consume finalFetched [0x97] .subsequentByte = fullImageConsLeaConsumed machine := by
    simp [finalFetched,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,
      OperandBus.refresh,OperandBus.ramPlatform,fullImageConsLeaConsumed,next]
  rw [← final]
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ _ _ _ _ _ _ fetch0
    (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0x8d [0x4d] _ _
      (by simp [fetched,PrefetchBus.appendWord,fresh,BusAccess.lowByte,BusAccess.highByte])
      (PrefetchBus.ReadBytes.consume false _ _ _ _ 0x4d [] _ _ rfl
        (PrefetchBus.ReadBytes.fetch false middle finalFetched _ _ _ _ _ _ _ fetch1
          (PrefetchBus.ReadBytes.consume false finalFetched _ _ _ 0x04 [0x97] [] []
            (by simp [finalFetched,PrefetchBus.appendWord,middle,Prefetch.consume,
              BusAccess.lowByte,BusAccess.highByte])
            (PrefetchBus.ReadBytes.done false _ _)))))

def fullCompile_cons_lea_fresh_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 246)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageConsLeaConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageConsLeaEvents machine
  bytes := [0x8d,0x4d,0x04]
  decoded := fullImageConsLeaDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullCompile_cons_lea_fresh_read compiled runtime cs fresh next owner }

end SlispCompiler.Correctness
