import SlispCompiler.Correctness.FullImageRead21LookParenCacheViewEvents
import SlispCompiler.Correctness.FullImageScannerBranchCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual compiler JA77 consumes naturally retained opcode or fresh RAM,
with original BP source view and actual taken/skip prefetch.
aided by Muse Spark and Codex. -/
def nativeGetTokenLookJa : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.branch .above 3)))
def nativeGetTokenLookAfterJa (before : SectorLisp.X86.State) : SectorLisp.X86.State :=
  SectorLisp.X86.RuntimeCore.execute false nativeGetTokenLookJa 2 before
theorem fullCompile_read21_look_paren_ja_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+32))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queueIn : before.bus.machine.prefetch.bytes=(if (target+29)%2=0 then [0x77] else []))
    (cursorIn : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+32+(if (target+29)%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeGetTokenLookAfterJa before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
        then BitVec.ofNat 16 (target+37) else BitVec.ofNat 16 (target+34)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
        then [] else if (target+29)%2=0 then [0xe9] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
        then BitVec.ofNat 16 (target+37) else BitVec.ofNat 16 (target+34+(if (target+29)%2=0 then 1 else 0))) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,_,base,_,whole⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+29-image.layout.codeStart=target-image.layout.codeStart+29 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+29)
      ([0x80,0xfa,0x29,0x77,3,0xe9,3,0,0xe9]++relativeBytes next (target+40)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using whole) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have bytes : FullImageScannerBranchBytes 3 .above before.bus.machine (target+32) := by
    constructor <;> rw [cs]
    · simpa [Nat.add_assoc,FullImageScannerBranchKind.opcode] using literal 3 0x77 (by simp)
    · simpa [Nat.add_assoc] using literal 4 3 (by simp)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound := fullCompile_getToken_delimiter_bound compiled found
  let queued := if (target+29)%2=0 then true else false
  obtain ⟨final,event,run,core,arch,resources,prefetch,words,readyFinal⟩ :=
    fullImage_scanner_branch_cache_view_events 3 .above queued profiles haltProfile waitProfile pre bytes fixed
      (by omega) entry (by by_cases even : (target+29)%2=0 <;> simpa [queued,even,FullImageScannerBranchKind.opcode] using queueIn)
      (by by_cases even : (target+29)%2=0 <;> simpa [queued,even] using cursorIn)
      (by
        dsimp [queued]
        split
        · intro _;omega
        · intro h;cases h) platform ready
  have canonical : final.bus.machine.arch=nativeGetTokenLookAfterJa before.bus.machine.arch := arch
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [canonical]
    cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero <;>
      simp [nativeGetTokenLookAfterJa,nativeGetTokenLookJa,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
        SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.conditionHolds,carry,zero]
  have ip : final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
      then BitVec.ofNat 16 (target+37) else BitVec.ofNat 16 (target+34)) := by
    rw [canonical]
    cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero <;>
      simp [nativeGetTokenLookAfterJa,nativeGetTokenLookJa,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
        SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.conditionHolds,carry,zero,entry,
        BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+33)))=0xe9 :=
    (fullImageCode_word_bytes before.bus.machine (target+33) fixed (by omega)).2.trans
      (by rw [cs];simpa [Nat.add_assoc] using literal 5 0xe9 (by simp))
  have advance : (BitVec.ofNat 16 (target+32) : Word)+1=BitVec.ofNat 16 (target+33) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+32) 1
  have consumed : (fullImageScannerBranchConsumed queued before.bus.machine (target+32)).prefetch.bytes=
      (if (target+29)%2=0 then [0xe9] else []) ∧
      (fullImageScannerBranchConsumed queued before.bus.machine (target+32)).prefetch.nextOffset=
        BitVec.ofNat 16 (target+34+(if (target+29)%2=0 then 1 else 0)) := by
    by_cases even : (target+29)%2=0
    · simp only [queued,even,↓reduceIte,fullImageScannerBranchConsumed]
      exact ⟨by change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+33)))]=[0xe9];rw [high],
        by change (BitVec.ofNat 16 (target+33) : Word)+2=_;simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+33) 2⟩
    · have even1 : (target+32)%2=0 := by omega
      simp only [queued,even,↓reduceIte,fullImageScannerBranchConsumed,Bool.false_eq_true,even1,Nat.add_zero]
      exact ⟨rfl,by change (BitVec.ofNat 16 (target+32) : Word)+2=_;simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+32) 2⟩
  have taken : FullImageScannerBranchKind.above.taken before.bus.machine.arch=
      SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above := rfl
  rw [taken] at prefetch
  have queue : final.bus.machine.prefetch.bytes=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
      then [] else if (target+29)%2=0 then [0xe9] else []) := by
    by_cases holds : SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above=true
    · rw [holds] at prefetch; simp only [↓reduceIte] at prefetch
      rw [prefetch];simp only [holds,↓reduceIte]
    · have falseHolds : SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above=false := Bool.eq_false_iff.mpr holds
      rw [falseHolds] at prefetch
      rw [prefetch];simp only [falseHolds];exact consumed.1
  have cursor : final.bus.machine.prefetch.nextOffset=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
      then BitVec.ofNat 16 (target+37) else BitVec.ofNat 16 (target+34+(if (target+29)%2=0 then 1 else 0))) := by
    by_cases holds : SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above=true
    · rw [holds] at prefetch;simp only [↓reduceIte] at prefetch
      rw [prefetch];simp only [holds,↓reduceIte]
      change (fullImageScannerBranchArch 3 .above before.bus.machine.arch).ip=_
      rw [fullImage_scanner_branch_arch]
      rw [←arch]
      simpa only [holds,↓reduceIte] using ip
    · have falseHolds : SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above=false := Bool.eq_false_iff.mpr holds
      rw [falseHolds] at prefetch
      rw [prefetch];simp only [falseHolds];exact consumed.2
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 3).take 2) whole
    have branchRelative : target+32-image.layout.codeStart=target-image.layout.codeStart+32 := by omega
    exact fullImage_literal_two_runtime_step (b0:=0x77) (b1:=3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,branchRelative,List.map_append,relativeBytes,wordBytes] using branchWindow)
      pre.nativeCode cs entry (by decide) (by decide) (by intro tail;rfl)
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [frame.2.1,frame.2.2.1];exact tokenRep.bytes i inside
  exact ⟨final,event,run,core,.cpu cpu (.zero _ world),
    canonical,ip,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,resources,tokenFinal,words,queue,cursor,readyFinal,keyboard.memory_frame frame.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_look_paren_ja_cache_view_events
