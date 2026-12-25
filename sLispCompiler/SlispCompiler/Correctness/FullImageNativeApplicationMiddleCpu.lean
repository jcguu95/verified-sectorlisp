import SlispCompiler.Correctness.FullImageNativeMoveAxCore
import SlispCompiler.Correctness.FullImageNativeMovSiAxCore
import SlispCompiler.Correctness.FullImageConsCpuCertificates
/- Actual loaded native middle bytes supply RuntimeCore CPU steps.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_ax_bytes_cpu {site : Nat} (machine : Machine) (immediate : Word)
    (bytes : FullImageNativeMoveAxBytes machine site immediate)
    (entry : machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step machine.arch
      (SectorLisp.X86.RuntimeCore.execute false (.moveWordImmediate .ax immediate) 3 machine.arch) := by
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch machine.arch).take 3=[0xb8,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_move_ax_core_decode immediate ((SectorLisp.X86.fetch machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

theorem fullImage_native_mov_si_ax_bytes_cpu {site : Nat} (machine : Machine) 
    (bytes : FullImageNativeMovSiAxBytes machine site)
    (entry : machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step machine.arch
      (SectorLisp.X86.RuntimeCore.execute false nativeSourceCellMovInstruction 2 machine.arch) := by
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch machine.arch).take 2=[0x89,0xc6] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_native_mov_si_ax_core_decode ((SectorLisp.X86.fetch machine.arch).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded

end SlispCompiler.Correctness
