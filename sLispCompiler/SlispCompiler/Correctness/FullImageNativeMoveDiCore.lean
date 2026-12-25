import SlispCompiler.Correctness.FullImageNativeMoveDiEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_di_core_decode (immediate : Word) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0xbf,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat]++suffix)=
      some (.base (.moveWordImmediate .di immediate),3) := by
  have computed : SectorLisp.X86.ArchitectureCore.decode ([0xbf,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat]++suffix)=
      some (.base (.moveWordImmediate .di (BitVec.ofNat 16 ((BusAccess.lowByte immediate).toNat+256*(BusAccess.highByte immediate).toNat))),3) := rfl
  rw [fullImageWord_bytes_reconstruct] at computed
  exact computed

theorem fullImage_native_move_di_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) :
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch=fullImageNativeMoveDiArch immediate before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveDiReturned,fullImageNativeMoveDiRetired,fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_native_move_di_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) (bytes : FullImageNativeMoveDiBytes before.bus.machine site immediate)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_native_move_di_returned_arch,fullImage_native_move_di_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0xbf,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_move_di_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (.moveWordImmediate .di immediate),3,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness
