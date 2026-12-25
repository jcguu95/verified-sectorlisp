import SlispCompiler.Correctness.FullImageNativeRamMovEvents
import SlispCompiler.Correctness.FullImageNativeSourceHeaderCpuSteps

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_native_ram_mov_core_decode (kind : FullImageNativeRamMovKind) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0x8b,(fullImageNativeRamMovModRM kind).toNat,(fullImageNativeRamMovDisplacement kind).toNat,0]++suffix)=
      some (.base (fullImageNativeRamMovInstruction kind),4) := by cases kind <;> rfl

theorem fullImage_native_ram_mov_fetch_decode (kind : FullImageNativeRamMovKind) (before : InputControl.State Memory) (site : Nat)
    (bytes : FullImageNativeRamMovBytes kind before.bus.machine site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (fullImageNativeRamMovInstruction kind),4) := by
  obtain ⟨byte0,byte1,byte2,byte3⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 4=[0x8b,(fullImageNativeRamMovModRM kind).toNat,(fullImageNativeRamMovDisplacement kind).toNat,0] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 4=[0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2,address 3]
    simp only [Nat.add_zero,byte0,byte1,byte2,byte3]
    rfl
  have decoded := fullImage_native_ram_mov_core_decode kind ((SectorLisp.X86.fetch before.bus.machine.arch).drop 4)
  rw [←fetched,List.take_append_drop] at decoded
  exact decoded

theorem fullImage_native_ram_mov_returned_core (kind : FullImageNativeRamMovKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) (bytes : FullImageNativeRamMovBytes kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_native_ram_mov_returned_arch,fullImage_native_ram_mov_arch]
  exact ⟨.base (fullImageNativeRamMovInstruction kind),4,fullImage_native_ram_mov_fetch_decode kind before site bytes entry,.base false _ _ _⟩

theorem fullImage_native_ram_mov_returned_cpu (kind : FullImageNativeRamMovKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) (bytes : FullImageNativeRamMovBytes kind before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch := by
  rw [fullImage_native_ram_mov_returned_arch,fullImage_native_ram_mov_arch]
  have decoded := fullImage_native_base_decode_cpu (fullImage_native_ram_mov_fetch_decode kind before site bytes entry)
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded]⟩

end SlispCompiler.Correctness
