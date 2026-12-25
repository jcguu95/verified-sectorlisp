import SlispCompiler.Correctness.FullImageNativeSourceQuoteCpuBios
import SlispCompiler.Correctness.FullImageNativeSourceDispatchResources
import SlispCompiler.Correctness.FullImageReturnResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- A successful word comparison is actual word identity, without assuming
source pointer equality or a selected successful machine history. -/
theorem nativeSource_word_sub_zero (left right : Word) : ((left-right)==0)=true ↔ left=right := by
  constructor
  · intro zero
    have difference : left-right=0 := by simpa only [beq_iff_eq] using zero
    have cancelled := BitVec.sub_add_cancel left right
    rw [difference] at cancelled
    change (0#16)+right=left at cancelled
    rw [BitVec.zero_add] at cancelled
    exact cancelled.symm
  · intro same;subst right;simp
/-- Native QUOTE body reads the current source argument's CAR and returns to
the actual caller, preserving the complete source/Common/Data resources.
The argument word identity is the contract supplied by the actual guard. -/
theorem fullCompile_native_source_quote_body_source_bios (world : BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {node site limit reserve : Nat} {tail localEnvironment arguments result rest : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 12,tail))
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (data : DataBytesLoaded image st)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (argumentWord : encodePtr arguments=BitVec.ofNat 16 (pointerWord tail))
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 (site+37))
    (upper : (st.regs .sp).toNat+3<32768) :
    RuntimeCore.Steps 3 st (nativeSourceQuoteFinal tail st) ∧ SectorLisp.X86.BiosExecution 3 st (nativeSourceQuoteFinal tail st) world world [] ∧
    AssemblyConcrete.Eval reader printer semantic (.cell node) localEnvironment semantic result [] ∧
    (nativeSourceQuoteFinal tail st).regs .ax=encodePtr result ∧ PtrInHeap semantic.eval.data.next result ∧
    (nativeSourceQuoteFinal tail st).ip=loadWord st .ss (st.regs .sp) ∧ (nativeSourceQuoteFinal tail st).regs .sp=st.regs .sp+2 ∧
    FullImageCallPre image semantic (nativeSourceQuoteFinal tail st) limit reserve localEnvironment ∧
    DataBytesLoaded image (nativeSourceQuoteFinal tail st) ∧ (∀ offset,loadWord (nativeSourceQuoteFinal tail st) .ss offset=loadWord st .ss offset) := by
  obtain ⟨cpu,bios,ip,sp,ax,memory,segments,code,words⟩ := fullCompile_native_source_quote_body_cpu_bios world compiled nodeBound original pre.nativeCode pre.codeSegment found entry
  have fields := assembly_fetch_words pre.representation.runtime.evaluation argumentCell
  have value : loadWord st .ds (BitVec.ofNat 16 (pointerWord tail))=encodePtr result := by rw [←argumentWord];exact fields.2.1
  have moved : FullImageCallPre image semantic (nativeSourceQuoteMoved tail st) limit reserve localEnvironment :=
    pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  have loaded : FullImageCallPre image semantic (nativeSourceQuoteLoaded tail st) limit reserve localEnvironment :=
    moved.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  have common : FullImageCallPre image semantic (nativeSourceQuoteFinal tail st) limit reserve localEnvironment :=
    loaded.return_control rfl rfl rfl upper rfl
  exact ⟨cpu,bios,AssemblyConcrete.Eval.quoted cell argumentCell,ax.trans value,fields.1.1,ip,sp,common,data,words⟩
end SlispCompiler.Correctness
