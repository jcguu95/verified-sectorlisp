import SlispCompiler.Correctness.FullImageMoveAlExecutionFrames
import SlispCompiler.Correctness.FullImageMoveAlBiosEvents
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SectorLisp.X86.PrintCharacterBios

/- Genuine list-printer MOV131/140/145 and its RAM-derived retained opcode.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_move_al_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve site : Nat} {immediate following : Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (location : (site=131 ∧ immediate=32 ∧ following=0x5e) ∨
      (site=140 ∧ immediate=249 ∧ following=0xe8) ∨ (site=145 ∧ immediate=46 ∧ following=0x34))
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageMoveAlArch immediate before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) ∧
      final.bus.machine.arch.regs=(SectorLisp.X86.writeByteReg before.bus.machine.arch .al immediate).regs ∧
      final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) immediate ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [] else [following]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if site%2=0 then 2 else 3)) := by
  have bounds : 122≤site ∧ site+3≤170 := by rcases location with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  have window := fullCompile_print_body_originalWindow (offset:=site) (length:=3) compiled pre.runtimeWrites (Or.inl bounds)
  have byte0 : SectorLisp.X86.binaryByte site=0xb0 := by rcases location with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  have byte1 : SectorLisp.X86.binaryByte (site+1)=immediate.toNat := by
    rcases location with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide
  have byte2 : SectorLisp.X86.binaryByte (site+2)=following.toNat := by
    rcases location with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> decide
  have bytes : FullImageMoveAlBytes immediate before.bus.machine site := by
    constructor <;> rw [pre.codeSegment]
    · exact (window 0 (by decide)).trans (by simp only [Nat.add_zero,byte0];rfl)
    · exact (window 1 (by decide)).trans (by change BitVec.ofNat 8 (SectorLisp.X86.binaryByte (site+1))=immediate;rw [byte1];exact (BitVec.ofNat_toNat 8 immediate).trans (BitVec.setWidth_eq immediate))
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_move_al_execution_resources false profiles haltProfile waitProfile pre data bytes fixed (by omega) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    have own := fullImage_move_al_returned_cpu immediate false profiles site before bytes entry
    have returnedArch := (fullImage_move_al_returned_frame profiles false site immediate before).1
    rw [returnedArch,fullImage_move_al_arch] at own
    rw [arch];exact own
  have actual : final.bus.machine.arch=fullImageMoveAlArch immediate before.bus.machine.arch := arch
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) := by
    rw [actual];change before.bus.machine.arch.ip+2=BitVec.ofNat 16 (site+2)
    rw [entry];exact BitVec.ofNat_add_ofNat site 2
  have regs : final.bus.machine.arch.regs=(SectorLisp.X86.writeByteReg before.bus.machine.arch .al immediate).regs := by rw [actual];rfl
  have ax : final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) immediate := by
    rw [regs];exact SectorLisp.X86.print_replace_low _ _
  have queues : final.bus.machine.prefetch.bytes=(if site%2=0 then [] else [following]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if site%2=0 then 2 else 3)) := by
    rw [prefetch]
    by_cases even : site%2=0
    · simp only [fullImageMoveAlConsumed,Bool.false_eq_true,ite_false,even,ite_true]
      change []=[] ∧ (BitVec.ofNat 16 site : Word)+2=BitVec.ofNat 16 (site+2)
      exact ⟨rfl,BitVec.ofNat_add_ofNat site 2⟩
    · simp only [fullImageMoveAlConsumed,Bool.false_eq_true,ite_false,even]
      have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 site : Word)+1))=following := by
        rw [show (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) from BitVec.ofNat_add_ofNat site 1]
        have pair := fullImageCode_word_bytes before.bus.machine (site+1) fixed (by omega)
        have followingByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))=following := by
          rw [pre.codeSegment];exact (window 2 (by decide)).trans (by change BitVec.ofNat 8 (SectorLisp.X86.binaryByte (site+2))=following;rw [byte2];exact (BitVec.ofNat_toNat 8 following).trans (BitVec.setWidth_eq following))
        exact pair.2.trans followingByte
      change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 site : Word)+1))]=[following] ∧
        ((BitVec.ofNat 16 site : Word)+1)+2=BitVec.ofNat 16 (site+3)
      exact ⟨congrArg (fun b : Byte => [b]) high,by rw [BitVec.add_assoc];exact BitVec.ofNat_add_ofNat site 3⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),actual,ip,regs,ax,
    by rw [actual];rfl,by rw [actual];rfl,by rw [actual];rfl,common,loaded,words,ready,queues.1,queues.2⟩
end SlispCompiler.Correctness
