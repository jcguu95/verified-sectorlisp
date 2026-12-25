/- Concrete MOV BX immediate event proof for the actual native prologue.
   Derived from the read exact MOV AX source with changed opcode/register.
   The AX call-pre execution wrapper is intentionally not copied because BX
   establishes its initial value before that contract.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeMoveBxEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_bx_core_decode (immediate : Word) (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0xbb,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat]++suffix)=
      some (.base (.moveWordImmediate .bx immediate),3) := by
  have computed : SectorLisp.X86.ArchitectureCore.decode ([0xbb,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat]++suffix)=
      some (.base (.moveWordImmediate .bx (BitVec.ofNat 16 ((BusAccess.lowByte immediate).toNat+256*(BusAccess.highByte immediate).toNat))),3) := rfl
  rw [fullImageWord_bytes_reconstruct] at computed
  exact computed

theorem fullImage_native_move_bx_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) :
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch=fullImageNativeMoveBxArch immediate before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveBxReturned,fullImageNativeMoveBxRetired,fullImageNativeMoveBxData,fullImageNativeMoveBxConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_native_move_bx_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) (bytes : FullImageNativeMoveBxBytes before.bus.machine site immediate)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_native_move_bx_returned_arch,fullImage_native_move_bx_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0xbb,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_move_bx_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (.moveWordImmediate .bx immediate),3,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_core_decode
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_arch
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_core
