import SlispCompiler.Correctness.FullImageFreshByteRead
import SlispCompiler.Correctness.FullImagePairlisCode

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisRepeatDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .jumpNear (.relative 0xffe9)
  formValid := by trivial
  length := 2
  remaining := [] }

def fullImagePairlisRepeatInitial (machine : Machine) : Machine := Prefetch.consume machine [] .firstByte

def fullImagePairlisRepeatConsumed (machine : Machine) : Machine :=
  fullImageFreshByteConsumed false (fullImagePairlisRepeatInitial machine)

def fullImagePairlisRepeatEvents (machine : Machine) : List PrefetchBus.Event :=
  [.consumed true 0xeb] ++ fullImageFreshByteEvents false (fullImagePairlisRepeatInitial machine) 0xe9

/-- The retained EB and the RAM byte at366 decode the actual short repeat.
Its E9 is a signed displacement, giving FFE9 and destination344. -/
def fullCompile_pairlis_repeat_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0xeb]) (next : machine.prefetch.nextOffset=366)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImagePairlisRepeatConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 365) (length := 2) (by decide) (by decide)
  have actual : machine.arch.memory (fullImageRetCodeAddress (fullImagePairlisRepeatInitial machine))=0xe9 := by
    change machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) machine.prefetch.nextOffset)=0xe9
    rw [cs,next]
    simpa [show SectorLisp.X86.binaryByte 366=233 by rfl] using window 1 (by decide)
  have first : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      [.consumed true 0xeb] [0xeb] (fullImagePairlisRepeatInitial machine) machine.arch.memory :=
    PrefetchBus.ReadBytes.consume true machine _ _ _ 0xeb [] [] [] queued (PrefetchBus.ReadBytes.done false _ _)
  have rest := fullImage_fresh_byte_read false (fullImagePairlisRepeatInitial machine) 0xe9 rfl actual owner
  have read := fullImage_read_append first rest
  exact { events := fullImagePairlisRepeatEvents machine
          bytes := [0xeb,0xe9]
          decoded := fullImagePairlisRepeatDecoded
          actualParse := rfl
          exhausted := rfl
          read := read }

end SlispCompiler.Correctness
