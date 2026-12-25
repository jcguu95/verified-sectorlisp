import SlispCompiler.Correctness.FullImageTeletypeStubLoaded

/- The declared IRET-only test firmware has a constructed zero-body witness.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_interrupt_slot_byte_frame {st : State} (layout : InterruptLayout st)
    (memory : Memory) (value : Word) {distance : Nat} (bound : 2≤distance ∧ distance≤6) {p : Address}
    (outside : p.toNat<31744+((st.regs .sp).toNat-6) ∨ 31744+(st.regs .sp).toNat≤p.toNat) :
    write16 memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)) value p=memory p := by
  have address : (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)).toNat=31744+((st.regs .sp).toNat-distance) := by
    rw [layout.ss,physical_boot_toNat,word_decrement_toNat _ distance (by have := layout.lower;omega)]
  have lower := layout.lower
  have upper := layout.upper
  exact write16_interval_frame (lower:=31744+((st.regs .sp).toNat-6)) (upper:=31744+(st.regs .sp).toNat)
    (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) outside

theorem fullImage_teletype_stub_entered {st : State} (loaded : FullImageTeletypeStubLoaded st)
    (layout : InterruptLayout st) (image : Word) :
    (interruptData st 16 2 image).segments .cs=0xf000 ∧ (interruptData st 16 2 image).ip=512 ∧
    ArchitectureCore.decode (fetch (interruptData st 16 2 image))=some (.iret,1) := by
  let entered := interruptData st 16 2 image
  have loaded1 := fullImage_teletype_stub_interrupt loaded layout 16 2 image
  have lower := layout.lower
  have cs : entered.segments .cs=0xf000 := by
    change read16 (write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) image)
      (physical (st.segments .ss) (st.regs .sp-4)) (st.segments .cs)) 66=0xf000
    change BitVec.ofNat 16
      ((write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) image)
        (physical (st.segments .ss) (st.regs .sp-4)) (st.segments .cs) 66).toNat+
       256*(write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) image)
        (physical (st.segments .ss) (st.regs .sp-4)) (st.segments .cs) 67).toNat)=0xf000
    have small (p : Address) (bounded : p.toNat≤67) :
        p.toNat<31744+((st.regs .sp).toNat-6) := by omega
    have slot4 (memory : Memory) (value : Word) (p : Address) (bounded : p.toNat≤67) :
        write16 memory (physical (st.segments .ss) (st.regs .sp-4)) value p=memory p :=
      fullImage_interrupt_slot_byte_frame (distance:=4) layout memory value (by decide) (Or.inl (small p bounded))
    have slot2 (memory : Memory) (value : Word) (p : Address) (bounded : p.toNat≤67) :
        write16 memory (physical (st.segments .ss) (st.regs .sp-2)) value p=memory p :=
      fullImage_interrupt_slot_byte_frame (distance:=2) layout memory value (by decide) (Or.inl (small p bounded))
    rw [slot4 _ _ 66 (by decide),slot4 _ _ 67 (by decide),slot2 _ _ 66 (by decide),slot2 _ _ 67 (by decide),loaded.vector2,loaded.vector3]
    rfl
  have ip : entered.ip=512 := by
    change read16 entered.memory 64=512
    change BitVec.ofNat 16 ((entered.memory 64).toNat+256*(entered.memory 65).toNat)=512
    rw [loaded1.vector0,loaded1.vector1];rfl
  have head : (fetch entered).take 1=[0xcf] := by
    unfold fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(entered.memory (physical (entered.segments .cs) (entered.ip+0))).toNat]=[0xcf]
    have zero : (entered.ip+0 : Word)=entered.ip := BitVec.add_zero _
    rw [zero,cs,ip,loaded1.stub];rfl
  have certificate : ∀ suffix : List Nat,ArchitectureCore.decode ([0xcf]++suffix)=some (.iret,1) := by
    intro suffix;cases suffix <;> rfl
  have decoded := certificate ((fetch entered).drop 1)
  rw [←head,List.take_append_drop] at decoded
  exact ⟨cs,ip,decoded⟩

theorem fullImage_teletype_stub_witness {st : State} (world : BiosWorld)
    (loaded : FullImageTeletypeStubLoaded st) (layout : InterruptLayout st)
    (function : readByteReg st .ah=14) :
    ∃ witness : TeletypeFirmwareWitness st world,
      witness.firmwareCount=0 ∧ witness.exited=interruptData st 16 2 (encodeFlags st.flags) ∧
      witness.request=teletypeRequest st ∧ witness.after={world with teletype:=world.teletype++[teletypeRequest st]} := by
  let image := encodeFlags st.flags
  let entered := interruptData st 16 2 image
  have valid : FlagsImage st.flags image := flags_encode_decode st.flags
  have words := interrupt_saved_words layout 16 2 image
  have savedFlags : loadWord entered .ss (entered.regs .sp+4)=image := words.2.2
  have abi : PutCharFirmwareFrame st entered image := by
    refine ⟨⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_,?_,?_,?_,?_,?_⟩
    · intro reg distinct;rfl
    · intro segment distinct;change (if segment=.cs then _ else st.segments segment)=_;rw [if_neg distinct]
    · rw [savedFlags];exact congrArg (fun flags : Flags => flags.direction) valid
    · rw [savedFlags];exact congrArg (fun flags : Flags => flags.interrupt) valid
    · rw [savedFlags];exact congrArg (fun flags : Flags => flags.trap) valid
    · intro point protection;rfl
  have request : teletypeRequest entered=teletypeRequest st := by unfold teletypeRequest;congr 1
  have service : BiosService entered entered world {world with teletype:=world.teletype++[teletypeRequest st]} (.teletype (teletypeRequest st)) := by
    rw [←request];exact .teletype world (by change readByteReg st .ah=14;exact function)
  let witness : TeletypeFirmwareWitness st world :=
    ⟨image,0,entered,{world with teletype:=world.teletype++[teletypeRequest st]},teletypeRequest st,valid,
      .zero _,(fullImage_teletype_stub_entered loaded layout image).2.2,service,abi⟩
  exact ⟨witness,rfl,rfl,rfl,rfl⟩

end SlispCompiler.Correctness
