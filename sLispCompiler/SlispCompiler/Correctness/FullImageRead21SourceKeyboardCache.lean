import SlispCompiler.Correctness.FullImageKeyboardCacheMovEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardReturnReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Real compiler MOV BP,AX keeps source resources in the explicitly restored
original BP view; actual BP is the new input cache. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_cache_mov_returned_core (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageKeyboardCacheMovBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch := by
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x89,0xc5] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    rw [BitVec.ofNat_add_ofNat site 0,BitVec.ofNat_add_ofNat site 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x89,0xc5]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base nativeGetTokenCacheInstruction,2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have actual := (fullImage_keyboard_cache_mov_returned_frame profiles site before).1.trans (fullImage_keyboard_cache_mov_arch _)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch := by
    rw [actual];exact ⟨.base nativeGetTokenCacheInstruction,2,decoded,.base false _ _ _⟩
  have runtimeDecoded : SectorLisp.X86.RuntimeCore.decode ([0x89,0xc5]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (nativeGetTokenCacheInstruction,2) := rfl
  rw [←fetched,List.take_append_drop] at runtimeDecoded
  exact ⟨core,SectorLisp.X86.ArchitectureCore.base_step_restrict runtimeDecoded core⟩

theorem fullCompile_read21_source_keyboard_cache
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+4))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageGetTokenKeyboardCached before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+6) ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .ax ∧
      (∀ reg,reg≠.bp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+4)%2=0 then [] else [0xe8]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if (target+4)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,echo,actualFound,_,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (target+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have byte0 := literal 4 0x89 (by simp)
  have byte1 := literal 5 0xc5 (by simp)
  have byte2 := literal 6 0xe8 (by simp)
  rw [←pre.codeSegment] at byte0 byte1 byte2
  have bytes : FullImageKeyboardCacheMovBytes before.bus.machine (target+4) := ⟨byte0,by simpa [Nat.add_assoc] using byte1⟩
  have bound : target+9≤65536 := by
    have length := congrArg List.length whole
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let final := fullImageKeyboardCacheMovReturned profiles (target+4) before
  have run := fullImage_keyboard_cache_mov_event_step profiles haltProfile waitProfile bytes fixed (by omega)
    (quiet.cursor.trans entry) platform quiet
  obtain ⟨core,cpu⟩ := fullImage_keyboard_cache_mov_returned_core profiles (target+4) before bytes entry
  obtain ⟨arch,prefetch,segments,memory,flags,ip,bp,regs,_,_⟩ := fullImage_keyboard_cache_mov_returned_frame profiles (target+4) before
  let view := SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)
  have resources : FullImageExecutionPre image semantic view limit reserve :=
    pre.scratch_readonly compiled memory segments
      (by simpa [view,SectorLisp.X86.setReg] using regs .cx (by decide))
      (by simp [view,SectorLisp.X86.setReg])
      (by simpa [view,SectorLisp.X86.setReg] using regs .sp (by decide))
      (by simpa [view,SectorLisp.X86.setReg] using regs .bx (by decide))
      (by change final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction;rw [flags])
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have cursor1 : (BitVec.ofNat 16 (target+4) : Word)+(1 : Word)=BitVec.ofNat 16 (target+5) := by
    simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (target+4) 1)
  have high : (BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 (target+4) : Word)+(1 : Word))) : Byte)=(0xe8 : Byte) := by
    exact (congrArg (fun offset : Word => (BusAccess.highByte (fullImageFreshTripleWord before.bus.machine offset) : Byte)) cursor1).trans
      ((fullImageCode_word_bytes before.bus.machine (target+5) fixed (by omega)).2.trans
        (by simpa [Nat.add_assoc] using byte2))
  have naturalQueue : final.bus.machine.prefetch.bytes=(if (target+4)%2=0 then [] else [0xe8]) := by
    rw [prefetch]
    by_cases even : (target+4)%2=0
    · simp [fullImageKeyboardCacheMovConsumed,even,fullImageFreshTwoConsumed]
    · simp only [fullImageKeyboardCacheMovConsumed,even,ite_false,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      exact congrArg (fun byte : Byte => [byte]) high
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if (target+4)%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : (target+4)%2=0
    · simp only [fullImageKeyboardCacheMovConsumed,even,ite_true,fullImageFreshTwoConsumed]
      simpa [even,Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+4) 2
    · simp only [fullImageKeyboardCacheMovConsumed,even,ite_false,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      have next : (BitVec.ofNat 16 (target+4) : Word)+(3 : Word)=BitVec.ofNat 16 ((target+4)+3) := BitVec.ofNat_add_ofNat (target+4) 3
      simpa [even,Nat.add_assoc,BitVec.add_assoc] using next
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch.trans (fullImage_keyboard_cache_mov_arch _),
    by rw [ip,entry];exact BitVec.ofNat_add_ofNat (target+4) 2,bp,regs,memory,segments,flags,resources,tokenPost,words,
    naturalQueue,naturalCursor,fullImage_keyboard_cache_mov_returned_ready profiles (target+4) before quiet.toNativeReady,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_core
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_cache
