import SlispCompiler.Correctness.FullImageAssocValueParse
import SlispCompiler.Correctness.FullImageFreshOddPairRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual fresh Car385 bytes include the speculative RET387 opcode. -/
theorem fullCompile_quote_value_bytes {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshOddPairByte machine 385=0x8b ∧
    fullImageFreshTripleWord machine 386=0xc305 := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=385) (length:=3) (by decide) (by decide)
  have opcode : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 385)=0x8b := window 0 (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386)=0x05 := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387)=0xc3 := window 2 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 386)=0xc305 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact ⟨by unfold fullImageFreshOddPairByte;rw [cs];exact opcode,word⟩

def fullCompile_quote_value_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=385) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshOddPairConsumed machine 385) machine.arch.memory machine.arch.memory := by
  obtain ⟨opcode,word⟩ := fullCompile_quote_value_bytes compiled runtime cs
  have read := fullImage_fresh_odd_pair_read machine 385 fresh next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  have readExact : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshOddPairEvents machine 385) [0x8b,0x05] (fullImageFreshOddPairConsumed machine 385) machine.arch.memory := by
    simpa only [show (385 : Word)+1=386 by decide,opcode,word,show BusAccess.lowByte (0xc305 : Word)=0x05 by decide] using read
  exact {
    events := fullImageFreshOddPairEvents machine 385
    bytes := [0x8b,0x05]
    decoded := fullImageAssocValueDecoded
    actualParse := rfl
    exhausted := rfl
    read := readExact }

end SlispCompiler.Correctness
