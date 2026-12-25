import SlispCompiler.Correctness.FullImageRead21InterruptFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual three INT stores retain all source resources in the unchanged caller
register/segment view; handler CS/SP are separately charged. Aided by Muse Spark and Codex. -/
theorem FullImageExecutionPre.read21_interrupt_memory {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (covered : 6≤reserve) (flags : Word) :
    FullImageExecutionPre image semantic (setMemory st (interruptData st 0x16 2 flags).memory) limit reserve := by
  let savedFlags := storeWord st .ss (st.regs .sp-BitVec.ofNat 16 2) flags
  let savedCS := storeWord savedFlags .ss (savedFlags.regs .sp-BitVec.ofNat 16 4) (st.segments .cs)
  let savedIP := storeWord savedCS .ss (savedCS.regs .sp-BitVec.ofNat 16 6) (st.ip+2)
  have first : FullImageExecutionPre image semantic savedFlags limit reserve :=
    FullImageExecutionPre.interrupt_scratch_store compiled pre (by omega) flags
  have second : FullImageExecutionPre image semantic savedCS limit reserve :=
    FullImageExecutionPre.interrupt_scratch_store compiled first (by omega) _
  have third : FullImageExecutionPre image semantic savedIP limit reserve :=
    FullImageExecutionPre.interrupt_scratch_store compiled second (by omega) _
  exact third
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.read21_interrupt_memory
