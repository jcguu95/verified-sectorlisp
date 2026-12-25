import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageInternAppendArithmetic
import SlispCompiler.Correctness.FullImageInternAppendResources
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual compiler CMP reads symbolLimit; resource room derives above=false.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_cmp_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+13))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (sum : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1))
    (room : semantic.finish+token.length+1≤image.layout.symbolLimit)
    (queue : before.bus.machine.prefetch.bytes=[]) (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+13))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageNativeCmpAxReturned false profiles (target+13) (BitVec.ofNat 16 image.layout.symbolLimit) before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x77]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,_,_,_,window,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+13-image.layout.codeStart=target-image.layout.codeStart+13 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+13)
      ([0x3d]++wordBytes image.layout.symbolLimit++[0x77,3,0xe9,3,0,0xe9]++relativeBytes error (target+24)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,wordBytes,relativeBytes] using window) pre.projection.nativeCode
  let immediate : Word := BitVec.ofNat 16 image.layout.symbolLimit
  have low : BusAccess.lowByte immediate=BitVec.ofNat 8 (image.layout.symbolLimit%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [immediate,BusAccess.lowByte,BitVec.toNat_ofNat];omega
  have high : BusAccess.highByte immediate=BitVec.ofNat 8 (image.layout.symbolLimit/256%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [immediate,BusAccess.highByte,BitVec.toNat_ofNat];omega
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have b0 := literal 0 0x3d (by simp [wordBytes])
  have b1 := literal 1 (BitVec.ofNat 8 (image.layout.symbolLimit%256)) (by simp [wordBytes])
  have b2 := literal 2 (BitVec.ofNat 8 (image.layout.symbolLimit/256%256)) (by simp [wordBytes])
  have b3 := literal 3 0x77 (by simp [wordBytes])
  rw [←cs] at b0 b1 b2 b3
  have bytes : FullImageNativeCmpAxBytes before.bus.machine (target+13) immediate :=
    ⟨by simpa only [Nat.add_zero] using b0,b1.trans low.symm,b2.trans high.symm⟩
  have bound : target+17≤65536 := by
    have size := congrArg List.length window
    simp [wordBytes,relativeBytes] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queueInput : before.bus.machine.prefetch.bytes=if false then [0x3d] else [] := queue
  have cursorInput : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+13+(if false then 1 else 0)) := by simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using cursor
  have run := fullImage_native_cmp_ax_event_step false profiles haltProfile waitProfile bytes fixed (by omega) queueInput cursorInput
    (by intro impossible;cases impossible) ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  let final := fullImageNativeCmpAxReturned false profiles (target+13) immediate before
  have core := fullImage_native_cmp_ax_returned_core false profiles (target+13) immediate before bytes entry
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0x3d,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry,BitVec.ofNat_add_ofNat (target+13) 0,BitVec.ofNat_add_ofNat (target+13) 1,BitVec.ofNat_add_ofNat (target+13) 2]
    simp only [Nat.add_zero,bytes.1,bytes.2.1,bytes.2.2];rfl
  have decoded := fullImage_native_cmp_ax_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [←fetched,List.take_append_drop] at decoded
  obtain ⟨arch,prefetch,regs,segments,memory,ip,_,_⟩ := fullImage_native_cmp_ax_returned_frame profiles false (target+13) immediate before
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch,fullImage_native_cmp_ax_arch];exact fullImageCons_base_cpu decoded
  have notAbove : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false := by
    rw [arch,fullImage_native_cmp_ax_arch]
    change SectorLisp.X86.conditionHolds (SectorLisp.X86.aluFlags .cmp (before.bus.machine.arch.regs .ax) immediate before.bus.machine.arch.flags) .above=false
    rw [sum]
    exact intern_append_cmp_not_above semantic.finish (token.length+1) image.layout.symbolLimit before.bus.machine.arch.flags
      (by simpa only [Nat.add_assoc] using room) (fullCompile_symbol_limit compiled)
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch,fullImage_native_cmp_ax_arch];rfl
  have resources := pre.readonly_frame compiled memory segments (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by unfold SectorLisp.X86.loadWord;rw [memory,segments]
  obtain ⟨naturalQueue,naturalCursor⟩ := fullImage_native_cmp_ax_returned_fresh_queue profiles before (target+13) immediate 0x77 fixed (by omega)
    (by simpa only [Nat.add_assoc] using b3)
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) := by
    rw [ip,entry]
    change BitVec.ofNat 16 (target+13) + BitVec.ofNat 16 3 = BitVec.ofNat 16 (target+16)
    simpa only [show target+13+3=target+16 by omega] using BitVec.ofNat_add_ofNat (target+13) 3
  have finalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x77]) := by
    by_cases even : target%2=0
    · have p : (target+13)%2≠0 := by omega
      simpa only [p,even,ite_false,ite_true] using naturalQueue
    · have p : (target+13)%2=0 := by omega
      simpa only [p,even,ite_false,ite_true] using naturalQueue
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+(if target%2=0 then 0 else 1)) := by
    by_cases even : target%2=0
    · have p : (target+13)%2≠0 := by omega
      simpa [p,even,Nat.add_assoc] using naturalCursor
    · have p : (target+13)%2=0 := by omega
      simpa [p,even,Nat.add_assoc] using naturalCursor
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),finalIp,
    notAbove,regs,memory,segments,resources,tokenPost,words,finalQueue,finalCursor,
    fullImage_native_cmp_ax_returned_ready false profiles (target+13) immediate before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_cmp_source_events
