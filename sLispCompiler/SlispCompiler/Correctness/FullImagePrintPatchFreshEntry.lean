import SlispCompiler.Correctness.FullImageGcPatchFreshEntry

/- Actual PRINT170 patch; shared decoder and RAM proofs are retained.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

def fullImagePrintPatchDisplacement (target : Nat) : Word :=
  BitVec.ofNat 16 (target+65536-173)

def fullImagePrintPatchAfter (before : ArchitecturalState) (target : Nat) : ArchitecturalState :=
  SectorLisp.X86.setIp before (before.ip+3+fullImagePrintPatchDisplacement target)

/-- Compiler patch membership supplies the actual opcode and displacement
bytes; both RAM refills are retained in the three-byte read history. -/
theorem fullCompile_print_patch_code_bytes {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target) :
    BusAccess.lowByte (fullImageFreshTripleWord machine 170) = 0xe9 ∧
    BusAccess.highByte (fullImageFreshTripleWord machine 170) = BusAccess.lowByte (fullImagePrintPatchDisplacement target) ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (170+2)) = BusAccess.highByte (fullImagePrintPatchDisplacement target) := by
  have shape := fullCompile_runtimeBuiltShape compiled
  have member (index : Nat) (bound : index < 3) :=
    runtimeCode_selectedPatch_member (shape := shape) found bound (by omega : 170+index < 471)
      (by intro runtime index built inside; exact buildRuntime_printPatch_getElem? found built (by omega))
  have byte0 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 170) = 0xe9 := by
    rw [cs]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 170 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 170 4 target)[0]?.getD 0)) (member 0 (by decide))
  have byte1 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 171) =
      BusAccess.lowByte (fullImagePrintPatchDisplacement target) := by
    rw [cs,fullImagePrintPatchDisplacement,fullImageWord_ofNat_lowByte]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 171 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 170 4 target)[1]?.getD 0)) (member 1 (by decide))
  have byte2 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 172) =
      BusAccess.highByte (fullImagePrintPatchDisplacement target) := by
    rw [cs]
    simpa [BusAccess.highByte,fullImagePrintPatchDisplacement,resolvedRuntimePatchBytes,relativeBytes,wordBytes,
      fullImageByte_ofNat_mod] using
      runtime 172 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 170 4 target)[2]?.getD 0)) (member 2 (by decide))
  refine ⟨?_,?_,?_⟩
  · exact (fullImageRam_read16_lowByte _ _).trans byte0
  · rw [fullImageFreshTripleWord,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (machine.arch.segments .cs) 170+1 =
      SectorLisp.X86.physical (machine.arch.segments .cs) 171 by
        rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    exact byte1
  · exact (fullImageRam_read16_lowByte _ _).trans byte2

def fullCompile_print_patch_fresh_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 170)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTripleConsumed machine 170)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshTripleEvents machine 170
  bytes := [0xe9,BusAccess.lowByte (fullImagePrintPatchDisplacement target),BusAccess.highByte (fullImagePrintPatchDisplacement target)]
  decoded := fullImageNearJumpDecoded (fullImagePrintPatchDisplacement target)
  actualParse := fullImage_near_jump_decode _
  exhausted := rfl
  read := by
    have bytes := fullCompile_print_patch_code_bytes compiled runtime cs found
    have read := fullImage_fresh_triple_read machine 170 fresh next owner
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
        (fullCompile_loaderCertificate compiled).addresses.executionSegment])
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
        (fullCompile_loaderCertificate compiled).addresses.executionSegment])
    rw [bytes.1,bytes.2.1,bytes.2.2] at read
    exact read }

end SlispCompiler.Correctness
