import SlispCompiler.Correctness.FullImageLabel5CpuSites

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_branch_returned_cpu (kind : FullImageNativeBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageNativeBranchBytes kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_native_branch_returned_arch,fullImage_native_branch_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[kind.opcode.toNat,3] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_native_branch_core_decode kind ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

theorem fullImage_native_relative_jump_cpu {image : Image} {machine : SectorLisp.X86.State}
    {site target : Nat}
    (loaded : NativeGcRelativeJumpLoaded image machine site target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false
        (nativeGcRelativeJumpInstruction site target) 3 machine) := by
  have fetched := fetch_nativeGc_relativeJump loaded cs ip
  have decoded := resolvedRuntimePatch_prefix_decode site target
    ((SectorLisp.X86.fetch machine).drop 3)
  have decoded' : SectorLisp.X86.ArchitectureCore.decode
      (([0xe9] ++ relativeBytes target (site+3)) ++
        (SectorLisp.X86.fetch machine).drop 3) =
      some (.base (nativeGcRelativeJumpInstruction site target),3) := by
    simpa [nativeGcRelativeJumpInstruction,Nat.add_assoc] using decoded
  rw [← fetched,List.take_append_drop] at decoded'
  have cpuDecoded := fullImage_native_base_decode_cpu decoded'
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

theorem fullImage_native_jump_target_cpu {image : Image} {st : ArchitecturalState} {site target : Nat}
    (loaded : NativeGcRelativeJumpLoaded image st site target)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (bound : site+3≤65536)
    (entry : st.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.setIp st (BitVec.ofNat 16 target)) := by
  have cpu := fullImage_native_relative_jump_cpu loaded cs entry
  have ip := resolvedRuntimePatch_execute_ip st site target bound entry
  have arch : SectorLisp.X86.RuntimeCore.execute false (nativeGcRelativeJumpInstruction site target) 3 st =
      SectorLisp.X86.setIp st (BitVec.ofNat 16 target) := by
    apply congrArg (SectorLisp.X86.setIp st)
    exact ip
  rw [arch] at cpu
  exact cpu

end SlispCompiler.Correctness
