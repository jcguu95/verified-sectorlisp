import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardCache
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardCall
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 continues through the actual relocated CALL149; BP holds
input while the original cache is an explicit resource view.
aided by Muse Spark and Codex. -/
theorem fullImage_native_call_upper_data_word (machine : SectorLisp.X86.State) (site target : Nat)
    (ss : machine.segments .ss=0x7c0) (ds : machine.segments .ds=0x7c0)
    (lower : 2≤(machine.regs .sp).toNat) (offset : Word) (above : (machine.regs .sp).toNat≤offset.toNat) :
    SectorLisp.X86.loadWord (nativeNearCallState machine site target) .ds offset=SectorLisp.X86.loadWord machine .ds offset := by
  have stack : (machine.regs .sp-2).toNat=(machine.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 lower
  have address : (SectorLisp.X86.physical (machine.segments .ss) (machine.regs .sp-2)).toNat=
      31744+(machine.regs .sp).toNat-2 := by rw [ss,SectorLisp.X86.physical_boot_toNat,stack];omega
  have point : (SectorLisp.X86.physical (machine.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,SectorLisp.X86.physical_boot_toNat]
  have next := SectorLisp.X86.address_next_toNat
    (show (SectorLisp.X86.physical (machine.segments .ds) offset).toNat+1<1048576 by rw [point];have h:=offset.isLt;omega)
  have bytes (p : SectorLisp.X86.Address) (high : 31744+(machine.regs .sp).toNat≤p.toNat) :
      SectorLisp.X86.write16 machine.memory (SectorLisp.X86.physical (machine.segments .ss) (machine.regs .sp-2))
        (BitVec.ofNat 16 (site+3)) p=machine.memory p := by
    exact SectorLisp.X86.write16_interval_frame
      (lower:=31744+(machine.regs .sp).toNat-2) (upper:=31744+(machine.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) (Or.inr high)
  change SectorLisp.X86.read16 (SectorLisp.X86.write16 machine.memory
    (SectorLisp.X86.physical (machine.segments .ss) (machine.regs .sp-2)) (BitVec.ofNat 16 (site+3)))
    (SectorLisp.X86.physical (machine.segments .ds) offset)=_
  unfold SectorLisp.X86.loadWord SectorLisp.X86.read16
  rw [bytes _ (by rw [point];omega),bytes _ (by rw [next,point];omega)]

theorem fullCompile_apply_read_source_keyboard_call
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (nativeReserve : 15906≤reserve)
    (nonspace : 32<(AssemblyConcrete.readerInput semantic).pending.toNat)
    (capacity : 32768+4*semantic.eval.data.next≤65528)
    (available : world.keys=key::remaining)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target middle returned cached called prefixEvents serviceEvents moveEvent callEvent,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) prefixEvents (.ordinary middle) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary middle) serviceEvents (.ordinary returned) ∧
      serviceEvents.length=21 ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary returned) moveEvent (.ordinary cached) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary cached) callEvent (.ordinary called) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary middle) (serviceEvents++[moveEvent,callEvent]) (.ordinary called) ∧
      (serviceEvents++[moveEvent,callEvent]).length=23 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (prefixEvents++serviceEvents++[moveEvent,callEvent]) (.ordinary called) ∧
      SectorLisp.X86.ArchitectureCore.Steps 41 before.bus.machine.arch called.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 41 before.bus.machine.arch called.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      cached.bus.machine.arch=fullImageGetTokenKeyboardCached returned.bus.machine.arch ∧
      called.bus.machine.arch=nativeNearCallState cached.bus.machine.arch (target+46) 149 ∧
      called.bus.machine.arch.ip=149 ∧ called.bus.machine.arch.regs .ax=key.word ∧ called.bus.machine.arch.regs .bp=key.word ∧
      called.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+1 ∧
      SectorLisp.X86.TokenPrefixRep called.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg called.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.loadWord called.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg called.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-4) ∧
      called.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord called.bus.machine.arch .ss (called.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (target+49) ∧
      SectorLisp.X86.loadWord called.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord called.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before called ∧
      FullImageKeyboardEnvironment called.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,middle,returned,cached,prefixEvents,serviceEvents,moveEvent,found,scanFound,nextFound,symbolEq,cell,
    prefixRun,serviceRun,serviceLength,moveRun,serviceMove,serviceMoveLength,wholeMove,core40,bios40,cachedActual,cachedIp,
    cachedAX,cachedBP,cachedDI,cachedToken,firstBound,cachedDL,cachedBoundary,cachedPre,cachedStack,cachedSaved,
    cachedWords,cachedQueue,cachedCursor,cachedReady,_,cachedKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_cache auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  obtain ⟨called,callEvent,callRun,cpu1,core1,bios1,actual,calledIp,calledSp,pushed,queue1,cursor1,_,_,calledPre,
    token1,keyboard1,regs,segments,_,words1,quiet1⟩ :=
    fullCompile_read21_source_keyboard_call {world with keys:=remaining} profiles haltProfile waitProfile compiled cachedPre
      (childReserve:=reserve-4) (by omega) cachedKeyboard cachedToken (by omega) nextFound
      (by simpa [Nat.add_assoc] using cachedIp) (by simpa [Nat.add_assoc] using cachedQueue)
      (by simpa [Nat.add_assoc] using cachedCursor) platform {cachedReady with inputs:=rfl}
  have actual1 : called.bus.machine.arch=nativeNearCallState cached.bus.machine.arch (target+46) 149 := by simpa [Nat.add_assoc] using actual
  have ss : cached.bus.machine.arch.segments .ss=0x7c0 := by
    change (SectorLisp.X86.setReg cached.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)).segments .ss=0x7c0
    rw [cachedPre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : cached.bus.machine.arch.segments .ds=0x7c0 := cachedPre.representation.runtime.evaluation.heap.ds
  have lower : 512+(reserve-2)≤(cached.bus.machine.arch.regs .sp).toNat := cachedPre.room.lower
  have upper : (cached.bus.machine.arch.regs .sp).toNat+1<32768 := cachedPre.room.upper
  have boundary : SectorLisp.X86.loadWord called.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    rw [actual1]
    exact (fullImage_native_call_upper_data_word cached.bus.machine.arch (target+46) 149 ss ds (by omega) 0xfffe (by change _≤65534;omega)).trans cachedBoundary
  have saved : SectorLisp.X86.loadWord called.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)=185 := by
    rw [←cachedStack]
    exact (words1 _ (by omega) upper).trans cachedSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord called.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have dec : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
      SectorLisp.X86.word_decrement_toNat _ 2 (by have h:=pre.room.lower;omega)
    exact (words1 offset (by rw [cachedStack,dec];omega) bounded).trans (cachedWords offset above bounded)
  have pending : SectorLisp.X86.readByteReg called.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at cachedDL ⊢
    rw [regs .dx (by decide)];exact cachedDL
  have tail : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary cached) [callEvent] (.ordinary called) := .next callRun (.refl _)
  have pair : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary returned) [moveEvent,callEvent] (.ordinary called) := .next moveRun tail
  have totalQuiet : FullImageGcRecursiveEventQuiet before called :=
    {quiet1 with inputs:=quiet1.inputs.trans cachedReady.inputs}
  exact ⟨first,rest,target,middle,returned,cached,called,prefixEvents,serviceEvents,moveEvent,callEvent,
    found,scanFound,nextFound,symbolEq,cell,prefixRun,serviceRun,serviceLength,moveRun,callRun,
    RunControl.steps_trans serviceRun pair,by simp only [List.length_append,serviceLength,List.length_cons,List.length_nil],
    by simpa [List.append_assoc] using RunControl.steps_trans wholeMove tail,
    fullImageGcArchitectureCore_steps_trans core40 core1,by simpa using SectorLisp.X86.bios_execution_append bios40 bios1,
    cachedActual,actual1,calledIp,(regs .ax (by decide)).trans cachedAX,(regs .bp (by decide)).trans cachedBP,
    (regs .di (by decide)).trans cachedDI,token1,firstBound,pending,boundary,calledPre,
    by rw [calledSp,cachedStack];exact BitVec.sub_sub _ _ _,by simpa [Nat.add_assoc] using pushed,saved,callerWords,totalQuiet,keyboard1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_call_upper_data_word
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_call
