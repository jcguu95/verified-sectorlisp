import SlispCompiler.Correctness.FullImageAssocCode
import SlispCompiler.Correctness.FullImageGcCallerMovEvents
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocEnterDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .si) (.operand (.reg .dx))
  formValid := by decide,length := 2,remaining := [] }

def fullImageAssocEnterArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg .si) (.reg .dx)) 2 before

/-- Fresh atom routing supplies an actual aligned 89D6 RAM word at374. -/
def fullCompile_assoc_enter_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=374)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 374) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=374) (length:=2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 374)=0x89 := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 375)=0xd6 := window 1 (by decide)
  have actual : fullImageFreshTripleWord machine 374=0xd689 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 374+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 375 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  have read := fullImage_fresh_two_read true machine 374 fresh next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  rw [actual] at read
  exact {
    events := fullImageFreshTwoEvents true machine 374
    bytes := [0x89,0xd6]
    decoded := fullImageAssocEnterDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

theorem fullImage_assoc_enter_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageAssocEnterDecoded.instruction
      before before.memory [] (fullImageAssocEnterArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .si) (.operand (.reg .dx))
      (before.regs .dx) before.memory before.memory before.memory [] []
      (SectorLisp.X86.setReg before .si (before.regs .dx)) trivial
      (TransferBus.SourceRead.operand (.reg .dx : Operand .word) (before.regs .dx) before.memory before.memory []
        (OperandBus.Read.wordRegister .dx before.memory))
      (OperandBus.Write.wordRegister .si (before.regs .dx) before.memory))

end SlispCompiler.Correctness
