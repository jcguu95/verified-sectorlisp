import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageEvlisHeadPushBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadMovBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadCallBiosEvents
import SlispCompiler.Correctness.FullImageEvlisTailCallBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded

/- Actual Evlis sites preserve the declared BIOS bytes at their event endpoint.
Stack stores use the existing resource bounds. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_evlis_head_push_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment items head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 2+childReserve≤reserve)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval items=some (head,tail))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xff 227 228) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=gcFresh308After before.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x8b 229 230 ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvlisHeadPushReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_evlis_head_push_events profiles haltProfile waitProfile compiled pre platform quiet
  have arch : final.bus.machine.arch=gcFresh308After before.bus.machine.arch := rfl
  have recognized := runtimeOriginalWindow_evlisPrelude_step_227 (fullCompile_evlisPrelude_originalWindow compiled pre.runtimeWrites) pre.codeSegment quiet.entry
  have bytes : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))),2) := by
    have fetched := fetch_runtimeOriginalWindow_prefix
      ((fullCompile_evlisPrelude_originalWindow compiled pre.runtimeWrites).subwindow (skip:=0) (kept:=2) (by decide))
      pre.codeSegment quiet.entry (by decide) (by rw [SectorLisp.X86.Binary.size];decide)
    have decoded : SectorLisp.X86.RuntimeCore.decode ([255,49]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (.base (.core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))),2) := rfl
    have actual : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[255,49] := fetched
    rw [←actual,List.take_append_drop] at decoded;exact decoded
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (SectorLisp.X86.ArchitectureCore.base_step_restrict bytes core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : fullImageGcFreshPushValue before.bus.machine.arch=SectorLisp.X86.encodePtr tail := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .di+0)=_
    have zero : before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .di+0=before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .di := BitVec.add_zero _
    rw [zero,pre.bx,itemsWord,BitVec.add_comm];exact fields.2.2
  have common := fullImage_evlis_head_push_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [number];omega,by rw [number];have := pre.room.upper;omega⟩
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    intro i byte member
    rw [arch]
    rw [(fullImage_evlis_head_push_resources_frame before.bus.machine.arch).2.2.2.2.2.2.2.2]
    exact (data.fullImage_stack_store compiled layout (by rw [number];omega) (value:=fullImageGcFreshPushValue before.bus.machine.arch)) i byte member
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail := by
    rw [arch,fullImage_evlis_head_push_saved,value]
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [number];have := pre.room.upper;omega)
    (fullImageGcFreshPushValue before.bus.machine.arch)
  have kept : FullImageTeletypeStubLoaded final.bus.machine.arch := stored.memory_frame (by
    rw [arch];exact (fullImage_evlis_head_push_resources_frame before.bus.machine.arch).2.2.2.2.2.2.2.2)
  have keptKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    have storedKeyboard := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=fullImageGcFreshPushValue before.bus.machine.arch) ss
      (by rw [number];have := pre.room.upper;omega)
    exact storedKeyboard.memory_frame (by rw [arch];exact (fullImage_evlis_head_push_resources_frame before.bus.machine.arch).2.2.2.2.2.2.2.2)
  refine ⟨final,_,run,core,bios,arch,saved,fields.1.2,rfl,?_,common,loaded,?_,fullImage_evlis_head_push_quiet profiles before quiet,kept,keptKeyboard⟩
  · intro reg distinct
    change (gcFresh308After before.bus.machine.arch).regs reg=_
    simp [gcFresh308After,gcFresh308Instruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]
  · intro offset above bounded
    exact fullImage_evlis_head_push_caller_word ss (by omega) pre.room.upper above bounded

theorem fullCompile_evlis_head_mov_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment items head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval items=some (head,tail))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 229 230) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next head ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xe8 231 232 ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvlisHeadMovReturned profiles before
  have arch : final.bus.machine.arch=fullImageEvlisHeadMovArch before.bus.machine.arch := fullImage_evlis_head_mov_returned_arch profiles before
  obtain ⟨run,core⟩ := fullCompile_evlis_head_mov_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have cpu := fullCompile_evlis_head_mov_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr head := by
    rw [itemsWord];exact fields.2.1
  have result : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head := by rw [arch,fullImage_evlis_head_mov_ax];exact value
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [arch];exact fullImage_evlis_head_mov_resources pre
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_evlis_head_mov_caller_word _ _
  have finalQuiet := fullCompile_evlis_head_mov_quiet profiles compiled pre.runtimeWrites pre.codeSegment quiet
  have kept : FullImageTeletypeStubLoaded final.bus.machine.arch := stub.memory_frame (by rw [arch];rfl)
  have keptKeyboard := keyboard.memory_frame (show final.bus.machine.arch.memory=before.bus.machine.arch.memory by rw [arch];rfl)
  refine ⟨final,_,run,core,bios,result,fields.1.1,?_,common,loaded,words,finalQuiet,kept,keptKeyboard⟩
  intro reg distinct
  rw [arch]
  simp [fullImageEvlisHeadMovArch,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,distinct]


theorem fullCompile_evlis_head_call_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 2+childReserve≤reserve)
    (entry : before.bus.machine.arch.ip=231) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xe8 231 232) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=234 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvlisHeadCallReturned profiles before
  obtain ⟨event,run,core,common,loaded,ip,returnWord,resumed⟩ :=
    fullCompile_evlis_head_call_events profiles haltProfile waitProfile compiled pre covered entry data floor platform quiet
  have cpu := fullCompile_evlis_head_call_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [number];have := pre.room.upper;omega)
    (before.bus.machine.arch.ip+3)
  have kept : FullImageTeletypeStubLoaded final.bus.machine.arch := stored.memory_frame (by rfl)
  have keptKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    have storedKeyboard := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=before.bus.machine.arch.ip+3) ss (by rw [number];have := pre.room.upper;omega)
    exact storedKeyboard.memory_frame (by rfl)
  refine ⟨final,event,run,core,bios,ip,returnWord,rfl,?_,common,loaded,?_,resumed,kept,keptKeyboard⟩
  · intro reg distinct
    change (fullImageEvlisHeadCallArch before.bus.machine.arch).regs reg=_
    simp [fullImageEvlisHeadCallArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]
  · intro offset above bounded
    exact fullImage_evlis_head_call_caller_word ss lower pre.room.upper above bounded


theorem fullCompile_evlis_tail_call_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 2+childReserve≤reserve)
    (entry : before.bus.machine.arch.ip=236) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=223 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=239 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvlisTailCallReturned profiles before
  obtain ⟨event,run,core,common,loaded,ip,returnWord,resumed⟩ :=
    fullCompile_evlis_tail_call_events profiles haltProfile waitProfile compiled pre covered entry data floor platform quiet
  have cpu := fullCompile_evlis_tail_call_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [number];have := pre.room.upper;omega)
    (before.bus.machine.arch.ip+3)
  have kept : FullImageTeletypeStubLoaded final.bus.machine.arch := stored.memory_frame (by rfl)
  have keptKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    have storedKeyboard := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=before.bus.machine.arch.ip+3) ss (by rw [number];have := pre.room.upper;omega)
    exact storedKeyboard.memory_frame (by rfl)
  refine ⟨final,event,run,core,bios,ip,returnWord,rfl,?_,common,loaded,?_,resumed,kept,keptKeyboard⟩
  · intro reg distinct
    change (fullImageEvlisTailCallArch before.bus.machine.arch).regs reg=_
    simp [fullImageEvlisTailCallArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]
  · intro offset above bounded
    exact fullImage_evlis_tail_call_caller_word ss lower pre.room.upper above bounded


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_head_push_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evlis_head_mov_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evlis_head_call_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evlis_tail_call_keyboard_bios_events
