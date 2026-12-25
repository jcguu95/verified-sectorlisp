import SlispCompiler.Correctness.FullImageNativeSourceNearJumpBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Current source CAR determines the actual complete six-step first guard,
including its near-jump trampoline. CPU and BIOS use the same canonical final
state; the full six-step bus bridge is still a separate obligation. -/
theorem fullCompile_native_source_header_source_cpu_bios
    (world : BiosWorld) {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (covered : 2+childReserve≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : st.regs .ax=encodePtr (.cell node))
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps 6 st (setIp (nativeSourceHeader5 head st)
        (BitVec.ofNat 16 (if ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject))) ∧
      SectorLisp.X86.BiosExecution 6 st (setIp (nativeSourceHeader5 head st)
        (BitVec.ofNat 16 (if ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject))) world world [] ∧
      CodeBytesLoaded image (setIp (nativeSourceHeader5 head st)
        (BitVec.ofNat 16 (if ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject))) ∧
      (nativeSourceHeader3 st).regs .ax=encodePtr currentHead ∧
      loadWord (nativeSourceHeader5 head st) .ss ((nativeSourceHeader5 head st).regs .sp)=st.regs .si := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(st.regs .sp).toNat := by have := pre.room.lower;omega
  have number : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  obtain ⟨head,tail,reject,original,rejectFound,cpu,code,sp,saved⟩ := fullCompile_native_source_header6_cpu compiled nodeBound
    pre.nativeCode pre.codeSegment ss (by rw [number];have := pre.room.upper;omega) found entry
  have guard := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  rw [guard.2] at cpu code
  exact ⟨head,tail,reject,original,rejectFound,cpu,bios_execution_base_steps cpu world,code,guard.1,saved⟩
end SlispCompiler.Correctness
