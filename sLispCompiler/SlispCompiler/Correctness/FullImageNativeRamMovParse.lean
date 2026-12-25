import SlispCompiler.Correctness.FullImageNativeFourRead
import SlispCompiler.Correctness.FullImageGcFreshMovData

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageNativeRamMovKind where
  | sourceCar | sourceCdr | quoteBody
  deriving DecidableEq

def fullImageNativeRamMovModRM : FullImageNativeRamMovKind → Byte
  | .sourceCar | .sourceCdr => 0x84
  | .quoteBody => 0x85

def fullImageNativeRamMovDisplacement : FullImageNativeRamMovKind → Byte
  | .sourceCdr => 2
  | .sourceCar | .quoteBody => 0

def fullImageNativeRamMovEA : FullImageNativeRamMovKind → EA16
  | .sourceCar => ⟨.si,0,.word⟩
  | .sourceCdr => ⟨.si,2,.word⟩
  | .quoteBody => ⟨.di,0,.word⟩

def fullImageNativeRamMovDecoded (kind : FullImageNativeRamMovKind) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .ax) (.operand (.mem (fullImageNativeRamMovEA kind)))
  formValid := by cases kind <;> decide
  length := 4,remaining := [] }

theorem fullImage_native_ram_mov_decode (kind : FullImageNativeRamMovKind) :
    decode [0x8b,fullImageNativeRamMovModRM kind,fullImageNativeRamMovDisplacement kind,0]=
      .ok (fullImageNativeRamMovDecoded kind) := by cases kind <;> rfl

def FullImageNativeRamMovBytes (kind : FullImageNativeRamMovKind) (machine : Machine) (site : Nat) : Prop :=
  FullImageNativeFourBytes machine site 0x8b (fullImageNativeRamMovModRM kind) (fullImageNativeRamMovDisplacement kind) 0

def fullImageNativeRamMovParsed (kind : FullImageNativeRamMovKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageNativeRamMovBytes kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+4≤65536) (queue : machine.prefetch.bytes=if queued then [0x8b] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageNativeFourConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageNativeFourEvents queued machine site 0x8b
  bytes := [0x8b,fullImageNativeRamMovModRM kind,fullImageNativeRamMovDisplacement kind,0]
  decoded := fullImageNativeRamMovDecoded kind
  actualParse := fullImage_native_ram_mov_decode kind
  exhausted := rfl
  read := fullImage_native_four_read queued machine site _ _ _ _ bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness
