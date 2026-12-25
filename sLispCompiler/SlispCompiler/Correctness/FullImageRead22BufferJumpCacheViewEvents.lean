import SlispCompiler.Correctness.FullImageRead22BufferJaCacheViewEvents
import SlispCompiler.Correctness.FullImageNativeJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Both real assembler E9 paths from the actual JA endpoint; original BP
resource view, RAM, token and caller frames. aided by Muse Spark and Codex. -/
theorem fullCompile_read22_buffer_jump_cache_view_events (taken : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target)
    (entry : before.bus.machine.arch.ip=(if taken then BitVec.ofNat 16 (target+9) else BitVec.ofNat 16 (target+6)))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queueIn : before.bus.machine.prefetch.bytes=(if taken then [] else if (target)%2=0 then [] else [0xe9]))
    (cursorIn : before.bus.machine.prefetch.nextOffset=(if taken then BitVec.ofNat 16 (target+9) else BitVec.ofNat 16 (target+6+(if (target)%2=0 then 0 else 1))))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ next final event, lookupLabel image.labels 2=.ok next ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (if taken then BitVec.ofNat 16 (next) else BitVec.ofNat 16 (target+12)) ∧
      final.bus.machine.arch.ip=(if taken then BitVec.ofNat 16 (next) else BitVec.ofNat 16 (target+12)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,nextFound,base,whole,_⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target-image.layout.codeStart=target-image.layout.codeStart := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target)
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9]++relativeBytes (next) (target+12)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using whole) pre.nativeCode
  let site := if taken then target+9 else target+6
  let destination := if taken then next else target+12
  have loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site destination := by
    intro i byte selected
    have inside : i<3 := by
      have h := (List.getElem?_eq_some_iff.mp selected).1
      simpa [relativeBytes,wordBytes] using h
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    cases taken
    · have skip : relativeBytes (target+12) (target+6+3)=[3,0] := by
        unfold relativeBytes;rw [show target+12+65536-(target+6+3)=65539 by omega];rfl
      change (([0xe9]++relativeBytes (target+12) (target+6+3)).map (BitVec.ofNat 8))[i]?=some byte at selected
      rw [skip] at selected
      have picked : (([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9]++relativeBytes (next) (target+12)).map (BitVec.ofNat 8))[6+i]?=some byte := by
        rcases choices with rfl|rfl|rfl <;> simpa using selected
      simpa [site,show target+(6+i)=target+6+i by omega] using literal (6+i) byte picked
    · have picked : (([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9]++relativeBytes (next) (target+12)).map (BitVec.ofNat 8))[9+i]?=some byte := by
        rcases choices with rfl|rfl|rfl <;> simpa [site,destination,relativeBytes,wordBytes,Nat.add_assoc] using selected
      simpa [site,show target+(9+i)=target+9+i by omega] using literal (9+i) byte picked
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound := (fullCompile_read22_buffer_cmp_code compiled pre.nativeCode pre.codeSegment found).1
  let queued := if taken then false else if (target)%2=0 then false else true
  obtain ⟨final,event,run,cpu,core,arch,regs,memory,segments,flags,resources,words,quiet⟩ :=
    fullImage_native_jump_cache_view_events queued profiles haltProfile waitProfile pre loaded cs fixed (by cases taken <;> dsimp [site] <;> omega)
      (by cases taken <;> simpa [site] using entry)
      (by cases taken <;> by_cases even : (target)%2=0 <;> simpa [queued,even] using queueIn)
      (by cases taken <;> by_cases even : (target)%2=0 <;> simpa [queued,site,even] using cursorIn)
      (by cases taken <;> by_cases even : (target)%2=0 <;> simp [queued,site,even] <;> omega) platform ready
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  exact ⟨next,final,event,nextFound,run,cpu,core,.cpu cpu (.zero _ world),
    by cases taken <;> simpa [destination] using arch,by rw [arch];cases taken <;> rfl,
    regs,memory,segments,flags,resources,tokenFinal,words,quiet,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_jump_cache_view_events
