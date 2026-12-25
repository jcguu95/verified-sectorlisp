import SlispCompiler.Correctness.FullImageInternCopyResources
import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageLiteralRuntimeSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Genuine native REP and copied source state; aided by Muse Spark and Codex. -/
theorem fullCompile_intern_copy_execution {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : State} {frontier : Word} {limit reserve scratch target : Nat} {token : List Byte}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (tokenRep : ScratchTokenRep before scratch token) (nonempty : token≠[])
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 semantic.finish)
    (count : before.regs .cx=BitVec.ofNat 16 (token.length+1))
    (order : semantic.finish≤scratch) (sourceEnd : scratch+token.length+1<65536)
    (within : semantic.finish+token.length+1≤limit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+25)) :
    let out := internCopy before
    lookupLabel image.labels 33=.ok (target+27) ∧ SectorLisp.X86.BiosExecution 1 before out world world [] ∧
      FullImageInternSearchResources image (nativeInternAppendedSemantic semantic token) out frontier limit reserve ∧
      FullImageKeyboardEnvironment out world cursor ∧ out.ip=BitVec.ofNat 16 (target+27) ∧
      SymbolName out semantic.finish token ∧ out.regs .si=BitVec.ofNat 16 (scratch+token.length+1) ∧
      out.regs .di=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧ out.regs .cx=0 ∧
      out.segments=before.segments ∧ out.flags=before.flags ∧
      (∀ reg,reg≠.si → reg≠.di → reg≠.cx → out.regs reg=before.regs reg) ∧
      out.memory=forwardCopyBytes (token.length+1) before.memory
        (physical 0x7c0 (BitVec.ofNat 16 semantic.finish)) (physical 0x7c0 (BitVec.ofNat 16 scratch)) ∧
      (∀ offset : Word,(before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord out .ss offset=loadWord before .ss offset) := by
  obtain ⟨actual,error,returned,actualFound,_,returnedFound,returnedEq,base,_,_,_,_,_,window⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  subst returned
  have relative : target+25-image.layout.codeStart=target-image.layout.codeStart+25 := by omega
  have step : RuntimeCore.Step before (internCopy before) := fullImage_literal_two_runtime_step
    (instruction := .base (.base (.core .repMovsb))) (by omega)
    (by simpa only [relative] using window) pre.projection.nativeCode pre.projection.codeSegment entry
    (by decide) (by decide) (by intro tail;rfl)
  obtain ⟨outPre,name⟩ := fullImage_intern_copy_resources compiled pre tokenRep nonempty source destination count order sourceEnd within fields
  have ds : before.segments .ds=0x7c0 := pre.projection.representation.runtime.evaluation.heap.ds
  have es : before.segments .es=0x7c0 := by
    change (setReg before .cx frontier).segments .es=0x7c0
    rw [pre.projection.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : before.segments .ss=0x7c0 := by
    change (setReg before .cx frontier).segments .ss=0x7c0
    rw [pre.projection.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have forward : before.flags.direction=false := pre.projection.direction
  have bounded : limit<32768 := pre.projection.representation.spare.bounded
  have destinationEnd : semantic.finish+token.length+1<32768 := by omega
  have stackSeparate : semantic.finish+token.length+1≤(before.regs .sp).toNat := by
    have h : limit+1≤(before.regs .sp).toNat-reserve := pre.projection.room.spare
    omega
  have sourceNat : (before.regs .si).toNat=scratch := by rw [source];simp only [BitVec.toNat_ofNat];omega
  have destinationNat : (before.regs .di).toNat=semantic.finish := by rw [destination];simp only [BitVec.toNat_ofNat];omega
  have countNat : (before.regs .cx).toNat=token.length+1 := by rw [count];simp only [BitVec.toNat_ofNat];omega
  have sourceBound : (before.regs .si).toNat+(before.regs .cx).toNat<65536 := by rw [sourceNat,countNat];omega
  have destinationBound : (before.regs .di).toNat+(before.regs .cx).toNat<65536 := by rw [destinationNat,countNat];omega
  have frame := intern_copy_data_frame before
  have si := repMovsbLoop_forward_regs (before.regs .cx).toNat before forward (Nat.le_refl _) sourceBound destinationBound .si
  have di := repMovsbLoop_forward_regs (before.regs .cx).toNat before forward (Nat.le_refl _) sourceBound destinationBound .di
  have actualSi : (internCopy before).regs .si=BitVec.ofNat 16 (scratch+token.length+1) := by
    rw [internCopy,execute_repMovsb]
    change (repMovsbData before).regs .si=_
    simpa only [repMovsbData,sourceNat,countNat,Nat.add_assoc] using si
  have actualDi : (internCopy before).regs .di=BitVec.ofNat 16 (semantic.finish+token.length+1) := by
    rw [internCopy,execute_repMovsb]
    change (repMovsbData before).regs .di=_
    simpa only [repMovsbData,destinationNat,countNat,Nat.add_assoc] using di
  have cx : (internCopy before).regs .cx=0 := by
    rw [internCopy,execute_repMovsb]
    exact repMovsbData_cx_zero before forward sourceBound destinationBound
  refine ⟨returnedFound,bios_execution_base_steps (.succ step (.zero _)) world,outPre,
    keyboard.intern_copy source destination count forward ds es sourceEnd destinationEnd stackSeparate,?_,
    name,actualSi,actualDi,cx,frame.2.1,frame.2.2,frame.1,
    intern_copy_memory source destination count forward ds es sourceEnd destinationEnd,?_⟩
  · rw [internCopy,execute_repMovsb]
    change before.ip+2=_;rw [entry];exact BitVec.ofNat_add_ofNat (target+25) 2
  · intro offset above bound
    exact intern_copy_stack_word source destination count forward ds es ss sourceEnd destinationEnd (by omega) bound
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_copy_execution
