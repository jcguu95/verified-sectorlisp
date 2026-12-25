import SlispCompiler.Correctness.FullImageAssocValueQueue
import SlispCompiler.Correctness.FullImageFreshOddPairRead

/- Fresh385 fetch joins the already proved actual Assoc/CAR MOV endpoint.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullCompile_car_fresh_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=385) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 386 0xc305) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=385) (length:=3) (by decide) (by decide)
  have opcode : fullImageFreshOddPairByte machine 385=0x8b := by
    unfold fullImageFreshOddPairByte;rw [cs];exact window 0 (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386)=0x05 := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387)=0xc3 := window 2 (by decide)
  have word : fullImageFreshTripleWord machine 386=0xc305 := by
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 386)=0xc305
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  have read := fullImage_fresh_odd_pair_read machine 385 queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  have actual : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshOddPairEvents machine 385) [0x8b,0x05]
      (fullImageGcPairConsumed machine 386 0xc305) machine.arch.memory := by
    simpa only [fullImageFreshOddPairConsumed,show (385 : Word)+1=386 by rfl,word,opcode,
      show BusAccess.lowByte (0xc305 : Word)=0x05 by rfl] using read
  exact {
    events := fullImageFreshOddPairEvents machine 385
    bytes := [0x8b,0x05]
    decoded := fullImageAssocValueDecoded
    actualParse := rfl
    exhausted := rfl
    read := actual }
end SlispCompiler.Correctness
