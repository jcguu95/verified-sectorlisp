import SlispCompiler.Correctness.FullImagePutCharExchangeBiosEvents
/- Genuine PutChar resources independent of the changing DX role.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_exchange_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {cache : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (entry : before.bus.machine.arch.ip=157)
    (queue : before.bus.machine.prefetch.bytes=[0x92]) (next : before.bus.machine.prefetch.nextOffset=158)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.xchgReg .ax .dx) 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=158 ∧ final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .ax ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageXchgDxReturned true profiles before
  have run := fullImage_xchg_dx_event_step true profiles haltProfile waitProfile queue (by intro h;cases h) platform ready
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have window := fullCompile_print_body_originalWindow (offset:=157) (length:=1) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have actual : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x92 := by
    rw [cs,entry];exact window 0 (by decide)
  have core := fullImage_xchg_dx_returned_core true profiles before actual
  have arch : final.bus.machine.arch=SectorLisp.X86.execute (.xchgReg .ax .dx) 1 before.bus.machine.arch := fullImage_xchg_dx_returned_arch true profiles before
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.xchgReg .ax .dx)))),1) := by
    have fetched : SectorLisp.X86.fetch before.bus.machine.arch=146::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
      change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=146::_
      have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
      rw [zero,actual];rfl
    rw [fetched];rfl
  have cpu := fullImageCons_base_cpu decoded
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve :=
    pre.readonly_register_frame memory segments
      (by change final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx;rw [arch];rfl) rfl
      (by change final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp;rw [arch];rfl)
      (by change final.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx;rw [arch];rfl)
      (congrArg (fun flags : Flags => flags.direction) flags)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have ip : final.bus.machine.arch.ip=158 := by rw [arch];change before.bus.machine.arch.ip+1=158;rw [entry];rfl
  have readyFinal := fullImage_xchg_dx_returned_ready true profiles before ready
  have queueFinal : final.bus.machine.prefetch.bytes=[] := rfl
  have cursorFinal : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := (show final.bus.machine.prefetch.nextOffset=before.bus.machine.prefetch.nextOffset by rfl).trans (next.trans ip.symm)
  refine ⟨final,_,run,?_,core,?_,arch,ip,?_,?_,?_,memory,segments,flags,common,words,readyFinal.fresh queueFinal cursorFinal⟩
  · rw [arch];exact cpu
  · exact .cpu (by rw [arch];exact cpu) (.zero _ world)
  · rw [arch];rfl
  · rw [arch];rfl
  · intro reg ax dx;rw [arch];simp [SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,ax,dx]


end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_put_char_exchange_cache_view_events
