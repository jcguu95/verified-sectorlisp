import SlispCompiler.Correctness.FullImageNativeSourceCdrLoadBios
import SlispCompiler.Correctness.FullImagePopDiRestoreResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- POP SI releases the two actual saved-stack bytes while preserving all
heap/namespace/native/patched/data resources. -/
theorem FullImageCallPre.pop_si_restore {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (execute (.pop .si) 1 st) limit (reserve+2) environment := by
  have returned : FullImageCallPre image semantic (execute .ret 1 st) limit (reserve+2) environment :=
    pre.return_control_restore rfl rfl rfl upper rfl
  exact returned.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
def nativeSourceMovePop (node : Nat) (st : State) : State :=
  RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1
    (RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st)
/-- Actual compiler MOV AX,node; POP SI at source-label+33 reaches the source
body at+37. The result is the real saved stack word, not a chosen SI history. -/
theorem fullCompile_native_source_move_pop_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (data : DataBytesLoaded image st)
    (upper : (st.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 (site+33)) :
    RuntimeCore.Steps 2 st (nativeSourceMovePop node st) ∧ SectorLisp.X86.BiosExecution 2 st (nativeSourceMovePop node st) world world [] ∧
    (nativeSourceMovePop node st).ip=BitVec.ofNat 16 (site+37) ∧ (nativeSourceMovePop node st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
    (nativeSourceMovePop node st).regs .sp=st.regs .sp+2 ∧ (nativeSourceMovePop node st).regs .si=loadWord st .ss (st.regs .sp) ∧
    FullImageCallPre image semantic (nativeSourceMovePop node st) limit (reserve+2) localEnvironment ∧
    DataBytesLoaded image (nativeSourceMovePop node st) ∧ (∀ offset,loadWord (nativeSourceMovePop node st) .ss offset=loadWord st .ss offset) := by
  obtain ⟨head,tail,cell,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  let afterMove := RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st
  have move := nativeSourcePointer_move_cpu moved pre.codeSegment entry
  have moveIP : afterMove.ip=BitVec.ofNat 16 (site+36) := by
    change st.ip+3=BitVec.ofNat 16 (site+36);rw [entry];exact BitVec.ofNat_add_ofNat (site+33) 3
  have pop : RuntimeCore.Step afterMove (nativeSourceMovePop node st) :=
    nativeSourceSi_pop_cpu popped pre.codeSegment moveIP
  have cpu : RuntimeCore.Steps 2 st (nativeSourceMovePop node st) := .succ move (.succ pop (.zero _))
  have ip : (nativeSourceMovePop node st).ip=BitVec.ofNat 16 (site+37) := by
    change afterMove.ip+1=BitVec.ofNat 16 (site+37);rw [moveIP];exact BitVec.ofNat_add_ofNat (site+36) 1
  have moveCommon : FullImageCallPre image semantic afterMove limit reserve localEnvironment :=
    pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  have common : FullImageCallPre image semantic (nativeSourceMovePop node st) limit (reserve+2) localEnvironment :=
    moveCommon.pop_si_restore upper
  exact ⟨cpu,bios_execution_base_steps cpu world,ip,rfl,rfl,rfl,common,data,fun _ => rfl⟩
end SlispCompiler.Correctness
