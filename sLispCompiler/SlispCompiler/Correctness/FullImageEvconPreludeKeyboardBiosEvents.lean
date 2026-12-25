import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageEvconPushBiosEvents
import SlispCompiler.Correctness.FullImageEvconMovBiosEvents
import SlispCompiler.Correctness.FullImageEvconLodsBiosEvents
import SlispCompiler.Correctness.FullImageEvconCallBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
/- The actual Evcon prelude preserves loaded BIOS bytes through both bounded
stack stores and the readonly MOV/LODS steps. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
theorem fullCompile_evcon_push_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=390)
    (covered : 2+childReserve≤reserve)
    (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=fullImageFreshPushDiArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=391 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .di ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x8b 391 392 ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageFreshPushDiReturned profiles before
  have arch : final.bus.machine.arch=fullImageFreshPushDiArch before.bus.machine.arch := rfl
  have window := fullCompile_evconPrelude_originalWindow compiled pre.runtimeWrites
  have next : before.bus.machine.prefetch.nextOffset=390 := quiet.cursor.trans entry
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x57 := by
    unfold fullImageRetCodeAddress;rw [next,pre.codeSegment];exact window 0 (by decide)
  have run := fullImage_fresh_push_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world
    quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_push_di_returned_core profiles before quiet.cursor opcode
  have original : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x57 := by
    unfold fullImageRetCodeAddress at opcode;rw [quiet.cursor] at opcode;exact opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=87::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,original];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.push (.reg .di))))),1) := by rw [fetched];rfl
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch];exact fullImage_fresh_push_di_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have upper := pre.room.upper
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,by rw [offset];omega⟩
  have storedData := data.fullImage_stack_store compiled layout (value:=before.bus.machine.arch.regs .di) (by rw [offset];omega)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact storedData
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_fresh_push_di_caller_word ss lower upper above bounded
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    change (BusAccess.Target.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.prefetch.nextOffset)).aligned=true
    rw [next,fixed];decide
  have byte1 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 391)=0x8b := by
    rw [pre.codeSegment];exact window 1 (by decide)
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x8b := by
    unfold fullImageRetCodeWord fullImageRetCodeAddress;rw [next]
    exact (fullImageCode_word_bytes before.bus.machine 390 fixed (by decide)).2.trans byte1
  have queue : final.bus.machine.prefetch.bytes=[0x8b] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[0x8b]
    simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset=392 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=392
    simp [fullImageRetFreshConsumed,aligned,next]
  have ip : final.bus.machine.arch.ip=391 := by rw [arch];change before.bus.machine.arch.ip+1=391;rw [entry];rfl
  have finalQuiet : FullImagePairlisQueuedQuiet before final 0x8b 391 392 :=
    ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_fresh_push_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_fresh_push_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have firmware : FullImageTeletypeStubLoaded final.bus.machine.arch := by
    rw [arch]
    exact (fullImage_teletype_stub_stack_store stub ss (by rw [offset];omega) (before.bus.machine.arch.regs .di)).memory_frame rfl
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    rw [arch]
    exact (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.regs .di)
      ss (by rw [offset];omega)).memory_frame rfl
  refine ⟨final,_,run,core,bios,arch,ip,rfl,?_,?_,common,loaded,callers,finalQuiet,firmware,finalKeyboard⟩
  · intro reg distinct;rw [arch];simp [fullImageFreshPushDiArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.readOperand,distinct]
  · rw [arch];exact fullImage_fresh_push_di_saved _


theorem fullCompile_evcon_mov_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clauses clause rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 391 392) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next clause ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xad 393 394 ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvconMovReturned profiles before
  have arch : final.bus.machine.arch=fullImageEvconMovArch before.bus.machine.arch := fullImage_evcon_mov_returned_arch profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_mov_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have cpu := fullCompile_evcon_mov_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr clause := by
    rw [clausesWord];exact fields.2.1
  have result : final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause := by rw [arch,fullImage_evcon_mov_si];exact value
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [arch];exact fullImage_evcon_mov_resources pre
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_evcon_mov_caller_word _ _
  have finalQuiet := fullCompile_evcon_mov_quiet profiles compiled pre.runtimeWrites pre.codeSegment quiet
  refine ⟨final,_,run,core,bios,result,fields.1.1,?_,common,loaded,words,finalQuiet,stub.memory_frame (by rw [arch];rfl),keyboard.memory_frame (by rw [arch];rfl)⟩
  intro reg distinct
  rw [arch]
  simp [fullImageEvconMovArch,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,distinct]


theorem fullCompile_evcon_lods_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clause test body : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval clause=some (test,body))
    (clauseWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xad 393 394) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=394 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr test ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next test ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvconLodsReturned profiles before
  obtain ⟨run,core,arch⟩ := fullCompile_evcon_lods_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment quiet.entry platform quiet
  have cpu := fullCompile_evcon_lods_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have word : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .si)=SectorLisp.X86.encodePtr test := by rw [clauseWord];exact fields.2.1
  have value : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr test := by
    rw [arch];change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .si)=_;exact word
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+2 := by rw [arch];simp [SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.stringDelta,pre.direction]
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [arch];exact fullImage_pairlis_lods_resources pre
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by rw [arch];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    change before.bus.machine.prefetch.nextOffset=(SectorLisp.X86.pairlisArgument before.bus.machine.arch).ip
    change before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+1
    rw [quiet.cursor,quiet.entry];rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_lods_noGrant profiles before quiet.unlocked quiet.noGrant,fullImage_evcon_lods_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have ip : final.bus.machine.arch.ip=394 := by rw [arch];change before.bus.machine.arch.ip+1=394;rw [quiet.entry];rfl
  refine ⟨final,_,run,core,bios,ip,value,fields.1.1,si,?_,common,loaded,words,finalQuiet,stub.memory_frame (by rw [arch];rfl),keyboard.memory_frame (by rw [arch];rfl)⟩
  intro reg notAx notSi;rw [arch];simp [SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notAx,notSi]


theorem fullCompile_evcon_call_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 2+childReserve≤reserve)
    (entry : before.bus.machine.arch.ip=394) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=397 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvconCallReturned profiles before
  obtain ⟨event,run,core,common,loaded,ip,returnWord,resumed⟩ :=
    fullCompile_evcon_call_events profiles haltProfile waitProfile compiled pre covered entry data floor platform quiet
  have cpu := fullCompile_evcon_call_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have firmware : FullImageTeletypeStubLoaded final.bus.machine.arch := by
    change FullImageTeletypeStubLoaded (fullImageEvconCallArch before.bus.machine.arch)
    exact (fullImage_teletype_stub_stack_store stub ss (by rw [offset];have := pre.room.upper;omega) (before.bus.machine.arch.ip+3)).memory_frame rfl
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor :=
    (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.ip+3)
      ss (by rw [offset];have := pre.room.upper;omega)).memory_frame rfl
  refine ⟨final,event,run,core,bios,ip,returnWord,rfl,?_,common,loaded,?_,resumed,firmware,finalKeyboard⟩
  · intro reg distinct
    change (fullImageEvconCallArch before.bus.machine.arch).regs reg=_
    simp [fullImageEvconCallArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]
  · intro offset above bounded
    exact fullImage_evcon_call_caller_word ss lower pre.room.upper above bounded


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_push_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_mov_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_lods_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_call_keyboard_bios_events
