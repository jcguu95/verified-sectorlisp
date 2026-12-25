import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionBiosEvents
import SlispCompiler.Correctness.FullImageLabel5SourceSelection
import SlispCompiler.Correctness.FullImageEvalCellHeaderEvents
import SlispCompiler.Correctness.FullImageEvalCellBranchBiosEvents
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Current bounded cell words select the actual six-step label5 runtime
route, independently of AF and without assuming branch acceptance. -/
theorem fullImage_label5_cell_source_route {st : ArchitecturalState} {node : Nat}
    (bound : node<8192) (word : st.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (equalTarget notSignTarget : Nat) :
    fullImageLabel5RouteTarget equalTarget notSignTarget
      (SectorLisp.X86.RuntimeCore.execute false nativeLabel5TestInstruction 2 st)=415 ∧
    1+fullImageLabel5RouteCount
      (SectorLisp.X86.RuntimeCore.execute false nativeLabel5TestInstruction 2 st)=6 := by
  have number : 32768+4*node<65536 := by omega
  have nonzero : st.regs .ax≠BitVec.ofNat 16 0 := by
    rw [word];intro same
    have value := congrArg BitVec.toNat same
    simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt number] at value
  have negative : 32768≤(st.regs .ax).toNat := by
    rw [word];simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt number]
  have selected := fullImage_label5_test_source_selection st false equalTarget notSignTarget
  simpa only [nonzero,negative,↓reduceIte] using selected

/-- Actual label5, header, backward JE, RAM value load and RET form one
legal13-step event/Core/BIOS execution returning current-source QUOTE.
Fresh initial queue and explicit quiet RAM environment are entry conditions;
all later retained queues and fresh boundaries come from actual preceding
steps. Neither a successful history nor chosen event successor is an input. -/
theorem fullCompile_label5_quote_fallback_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<8192)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 5=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 13 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell node) localEnvironment semantic result [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,routed,routeEvents,routeRun,routeCore,routeBios,routeArch,routeCommon,routeData,routeWords,routeQuiet⟩ :=
    fullCompile_label5_execution_bios_events world false profiles haltProfile waitProfile pre data compiled found entry quiet.queue
      (quiet.cursor.trans entry) platform quiet.toNativeReady
  obtain ⟨target,count⟩ := fullImage_label5_cell_source_route nodeBound word equalTarget notSignTarget
  rw [target] at routeArch
  rw [count] at routeCore routeBios
  have routeIP : routed.bus.machine.arch.ip=415 := by rw [routeArch];rfl
  have routeWord : routed.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by rw [routeArch];exact word
  have routeSP : routed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [routeArch];rfl
  have ready : FullImageGcRecursiveEventQuiet routed routed := {routeQuiet with inputs:=rfl}
  obtain ⟨headed,headEvents,headRun,headCore,headBios,headObserved,headArch,post,headCommon,headData,headSP,headWords,headQuiet⟩ :=
    fullCompile_eval_cell_header_events world profiles haltProfile waitProfile compiled routeCommon routeData routeIP cell routeWord platform ready
  have headIP : headed.bus.machine.arch.ip=422 := post.entry
  have ready : FullImageGcRecursiveEventQuiet headed headed := {headQuiet with inputs:=rfl}
  obtain ⟨branched,branchEvent,branchRun,branchCore,branchBios,branchArch,branchIP,branchRegs,branchSegments,branchMemory,branchFlags,branchCommon,branchData,branchWords,branchQuiet⟩ :=
    fullCompile_eval_quote_branch_bios_events world profiles haltProfile waitProfile compiled headCommon headData headIP platform ready
  have zero : headed.bus.machine.arch.flags.zero=true := by rw [post.quoteFlag];simp [SectorLisp.X86.encodePtr]
  have branchEntry : branched.bus.machine.arch.ip=385 := by simpa only [zero,↓reduceIte] using branchIP
  have branchSP : branched.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    ((congrFun branchRegs .sp).trans headSP).trans routeSP
  have argumentWord : branched.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments :=
    (congrFun branchRegs .di).trans post.argumentWord
  have fields := SectorLisp.X86.assembly_fetch_words branchCommon.representation.runtime.evaluation argumentCell
  have value : SectorLisp.X86.loadWord branched.bus.machine.arch .ds (branched.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result := by
    rw [argumentWord];exact fields.2.1
  have ready : FullImageGcRecursiveEventQuiet branched branched := {branchQuiet with inputs:=rfl}
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,tailObserved,tailAX,tailIP,tailSP,finalCommon,finalData,tailWords,tailQuiet⟩ :=
    fullCompile_quote_tail_bios_events world profiles haltProfile waitProfile compiled branchCommon branchData value branchEntry
      (by rw [branchSP];exact upper) platform ready
  have run := RunControl.steps_trans routeRun (RunControl.steps_trans headRun
    (RunControl.steps_trans (.next branchRun (.refl _)) tailRun))
  have core : SectorLisp.X86.ArchitectureCore.Steps 13 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans routeCore (fullImageGcArchitectureCore_steps_trans headCore (.succ branchCore tailCore))
  have bios : SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world world [] :=
    SectorLisp.X86.bios_execution_append routeBios (SectorLisp.X86.bios_execution_append headBios (SectorLisp.X86.bios_execution_append branchBios tailBios))
  have caller (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (((tailWords offset).trans (branchWords offset)).trans (headWords offset)).trans (routeWords offset)
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [tailIP,branchSP];exact ((branchWords _).trans (headWords _)).trans (routeWords _)
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [tailSP,branchSP]
  have ready := routeQuiet.toNativeReady.trans (headQuiet.toNativeReady.trans (branchQuiet.toNativeReady.trans tailQuiet.toNativeReady))
  exact ⟨final,_,run,core,bios,AssemblyConcrete.Eval.quoted cell argumentCell,tailAX,fields.1.1,ip,sp,finalCommon,finalData,caller,
    ready.fresh tailQuiet.queue tailQuiet.cursor⟩
end SlispCompiler.Correctness
