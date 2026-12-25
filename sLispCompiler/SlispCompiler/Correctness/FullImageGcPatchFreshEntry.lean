import SlispCompiler.Correctness.FullImageFreshTripleRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

def fullImageNearJumpDecoded (displacement : Word) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .jumpNear (.relative displacement)
  formValid := by trivial
  length := 3
  remaining := [] }

theorem fullImage_near_jump_decode (displacement : Word) :
    SectorLisp.Intel8086.decode [0xe9,BusAccess.lowByte displacement,BusAccess.highByte displacement] =
      .ok (fullImageNearJumpDecoded displacement) := by
  have computed : SectorLisp.Intel8086.decode
      [0xe9,BusAccess.lowByte displacement,BusAccess.highByte displacement] =
      .ok (fullImageNearJumpDecoded (BitVec.ofNat 16
        ((BusAccess.lowByte displacement).toNat+256*(BusAccess.highByte displacement).toNat))) := rfl
  rw [fullImageWord_bytes_reconstruct] at computed
  exact computed

def fullImageGcPatchDisplacement (target : Nat) : Word :=
  BitVec.ofNat 16 (target+65536-307)

theorem fullImageWord_ofNat_lowByte (value : Nat) :
    BusAccess.lowByte (BitVec.ofNat 16 value) = BitVec.ofNat 8 (value%256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BusAccess.lowByte,BitVec.toNat_ofNat]
  omega

theorem fullImageWord_ofNat_highByte (value : Nat) :
    BusAccess.highByte (BitVec.ofNat 16 value) = BitVec.ofNat 8 (value/256%256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BusAccess.highByte,BitVec.toNat_ofNat]
  omega

theorem fullImageByte_ofNat_mod (value : Nat) :
    BitVec.ofNat 8 (value%256) = BitVec.ofNat 8 value := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- Compiler patch membership supplies the actual opcode and displacement
bytes; both RAM refills are retained in the three-byte read history. -/
theorem fullCompile_gc_patch_code_bytes {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    BusAccess.lowByte (fullImageFreshTripleWord machine 304) = 0xe9 ∧
    BusAccess.highByte (fullImageFreshTripleWord machine 304) = BusAccess.lowByte (fullImageGcPatchDisplacement target) ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (304+2)) = BusAccess.highByte (fullImageGcPatchDisplacement target) := by
  have shape := fullCompile_runtimeBuiltShape compiled
  have member (index : Nat) (bound : index < 3) :=
    runtimeCode_selectedPatch_member (shape := shape) found bound (by omega : 304+index < 471)
      (by intro runtime index built inside; exact buildRuntime_gcPatch_getElem? found built (by omega))
  have byte0 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 304) = 0xe9 := by
    rw [cs]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 304 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 304 4 target)[0]?.getD 0)) (member 0 (by decide))
  have byte1 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 305) =
      BusAccess.lowByte (fullImageGcPatchDisplacement target) := by
    rw [cs,fullImageGcPatchDisplacement,fullImageWord_ofNat_lowByte]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 305 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 304 4 target)[1]?.getD 0)) (member 1 (by decide))
  have byte2 : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 306) =
      BusAccess.highByte (fullImageGcPatchDisplacement target) := by
    rw [cs]
    simpa [BusAccess.highByte,fullImageGcPatchDisplacement,resolvedRuntimePatchBytes,relativeBytes,wordBytes,
      fullImageByte_ofNat_mod] using
      runtime 306 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 304 4 target)[2]?.getD 0)) (member 2 (by decide))
  refine ⟨?_,?_,?_⟩
  · exact (fullImageRam_read16_lowByte _ _).trans byte0
  · rw [fullImageFreshTripleWord,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (machine.arch.segments .cs) 304+1 =
      SectorLisp.X86.physical (machine.arch.segments .cs) 305 by
        rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    exact byte1
  · exact (fullImageRam_read16_lowByte _ _).trans byte2

def fullCompile_gc_patch_fresh_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 304)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTripleConsumed machine 304)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshTripleEvents machine 304
  bytes := [0xe9,BusAccess.lowByte (fullImageGcPatchDisplacement target),BusAccess.highByte (fullImageGcPatchDisplacement target)]
  decoded := fullImageNearJumpDecoded (fullImageGcPatchDisplacement target)
  actualParse := fullImage_near_jump_decode _
  exhausted := rfl
  read := by
    have bytes := fullCompile_gc_patch_code_bytes compiled runtime cs found
    have read := fullImage_fresh_triple_read machine 304 fresh next owner
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
        (fullCompile_loaderCertificate compiled).addresses.executionSegment])
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
        (fullCompile_loaderCertificate compiled).addresses.executionSegment])
    rw [bytes.1,bytes.2.1,bytes.2.2] at read
    exact read }

end SlispCompiler.Correctness
