import SlispCompiler.Correctness.FullImageAssocCode
import SlispCompiler.Correctness.FullImageGcCallerMovEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocBranchDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .conditionalJump .ne 0xf9
  formValid := by trivial,length := 2,remaining := [] }
def fullImageAssocBranchArch (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before .ne 0xf9 2

theorem fullImage_assoc_branch_arch (before : ArchitecturalState) :
    fullImageAssocBranchArch before=SectorLisp.X86.FullCore.execute (SectorLisp.X86.assocSiteInstruction .branch) 2 before := by
  cases zero : before.flags.zero <;>
    simp [fullImageAssocBranchArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
      ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.assocSiteInstruction,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]

def fullCompile_assoc_branch_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0x75]) (next : machine.prefetch.nextOffset=382)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 382 0x3cf9) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=381) (length:=3) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 382)=0xf9 := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 383)=0x3c := window 2 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 382)=0x3cf9 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 382+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 383 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events := fullImageGcPairEvents machine 382 0x75 0x3cf9
    bytes := [0x75,0xf9]
    decoded := fullImageAssocBranchDecoded
    actualParse := rfl
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner
      (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

end SlispCompiler.Correctness
