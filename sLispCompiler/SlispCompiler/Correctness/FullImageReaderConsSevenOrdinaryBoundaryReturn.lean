import SlispCompiler.Correctness.FullImageReaderConsSevenLiveSourceEvents
import SlispCompiler.Correctness.FullImageReaderConsTerminalSourceReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
/- Actual ordinary native allocation is the same architectural endpoint as
   the original source allocation; no initial-data or DX environment oracle.
   Aided by Muse Spark and Codex. -/
private theorem reader_cons_architecture_ext {a b : SectorLisp.X86.State}
    (regs : a.regs=b.regs) (segments : a.segments=b.segments) (ip : a.ip=b.ip)
    (flags : a.flags=b.flags) (memory : a.memory=b.memory) : a=b := by
  cases a; cases b; simp_all

open SectorLisp.X86 in
theorem fullImage_reader_cons_high_live_data_word {before : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next) (bx : before.regs .bx=2)
    (capacity : next+1<8192) {offset : SectorLisp.X86.Word}
    (high : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
    loadWord (cons6 before) .ds offset=loadWord before .ds offset := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses represented bx capacity
  have firstNext : (consFirst before+1).toNat=64512+4*next+1 := by
    rw [address_next_toNat (by rw [first];omega),first]
  have secondNext : (consSecond before+1).toNat=64512+4*next+3 := by
    rw [address_next_toNat (by rw [second];omega),second]
  have bytes (point : SectorLisp.X86.Address) (bound : 97276≤point.toNat) :
      (cons6 before).memory point=before.memory point := by
    apply cons_frame <;> apply address_ne_of_toNat_ne <;> first
      | (rw [first];omega)
      | (rw [second];omega)
      | (rw [firstNext];omega)
      | (rw [secondNext];omega)
  have physicalNat : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by
    rw [represented.ds,physical_boot_toNat]
  have nextNat : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [physicalNat];omega),physicalNat]
  have segments : (cons6 before).segments=before.segments := rfl
  unfold loadWord read16
  rw [segments,bytes _ (by rw [physicalNat];omega),bytes _ (by rw [nextNat];omega)]

/-- The same seven ordinary instructions implement original runtimeAlloc,
with exact returned representation and the original caller32766 boundary. -/
theorem fullCompile_reader_cons_seven_ordinary_boundary_return
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : Word}
    {head tail : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (capacity : semantic.eval.data.next+1<8192)
    (car : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr head)
    (cdr : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tail)
    (headBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next head)
    (tailBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next tail)
    (found : lookupLabel image.labels 6=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image (AssemblyConcrete.runtimeAlloc semantic head tail) final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell semantic.eval.data.next) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,run,core,memory,regs,segments,flags,ip,_,_,words,finalQuiet⟩ :=
    fullCompile_reader_cons_seven_live_source_events profiles haltProfile waitProfile compiled pre capacity found entry platform quiet
  obtain ⟨bios,outPre,outKeyboard,canonicalIp,ax,di,sp,dx,bp,canonicalSegments,canonicalFlags,_⟩ :=
    fullCompile_reader_cons_terminal_source_return compiled pre keyboard capacity car cdr headBound tailBound found entry
  have arch : final.bus.machine.arch=SectorLisp.X86.cons6 before.bus.machine.arch :=
    reader_cons_architecture_ext regs (segments.trans canonicalSegments.symm) (ip.trans canonicalIp.symm)
      (flags.trans canonicalFlags.symm) memory
  have highWords (offset : Word) (high : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    rw [arch]
    exact fullImage_reader_cons_high_live_data_word pre.representation.runtime.evaluation.heap pre.bx capacity high upper
  exact ⟨final,events,run,core,arch.symm ▸ bios,arch.symm ▸ outPre,arch.symm ▸ outKeyboard,
    ip,(congrFun regs .ax).trans ax,(congrFun regs .di).trans di,(congrFun regs .sp).trans sp,
    (congrFun regs .dx).trans dx,(congrFun regs .bp).trans bp,segments,flags,words,
    highWords,finalQuiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_seven_ordinary_boundary_return

#print axioms SlispCompiler.Correctness.fullImage_reader_cons_high_live_data_word
