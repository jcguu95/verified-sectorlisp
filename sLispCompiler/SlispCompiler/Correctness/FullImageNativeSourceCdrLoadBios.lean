import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The compiler's CDR LOAD reads the current semantic CDR at the actual
source-label+18 entry. All memory/caller/resource frames are retained. -/
theorem fullCompile_native_source_cdr_load_cpu_bios
    (world : BiosWorld) {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve : Nat} {localEnvironment head tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (data : DataBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : st.ip=BitVec.ofNat 16 (site+18))
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (head,tail)) (word : st.regs .si=encodePtr (.cell node)) :
    RuntimeCore.Step st (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) ∧
    SectorLisp.X86.BiosExecution 1 st (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) world world [] ∧
    (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st).regs .ax=encodePtr tail ∧ PtrInHeap semantic.eval.data.next tail ∧
    (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st).ip=BitVec.ofNat 16 (site+22) ∧
    FullImageCallPre image semantic (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) limit reserve localEnvironment ∧
    DataBytesLoaded image (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) ∧
    (∀ offset,loadWord (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) .ss offset=loadWord st .ss offset) := by
  obtain ⟨originalHead,originalTail,original,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  have cpu := nativeSourceCdr_load_cpu loaded pre.codeSegment entry
  have fields := assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st).regs .ax=encodePtr tail := by
    simpa [nativeSourceCdrLoadInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,effectiveOffset,setReg,setIp,word,loadWord] using fields.2.2
  have ip : (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st).ip=BitVec.ofNat 16 (site+22) := by
    change st.ip+4=BitVec.ofNat 16 (site+22)
    rw [entry];exact BitVec.ofNat_add_ofNat (site+18) 4
  have common : FullImageCallPre image semantic (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) limit reserve localEnvironment :=
    pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨cpu,.cpu cpu (.zero _ world),value,fields.1.2,ip,common,data,fun _ => rfl⟩
end SlispCompiler.Correctness
