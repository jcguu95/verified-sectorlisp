import SlispCompiler.Correctness.FullImageInternSearchResources
import SlispCompiler.Correctness.FullImageRegisterPushExecutionResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- PUSH AX temporarily puts the atom below the saved heap frontier.
Aided by Muse Spark and Codex. -/
structure FullImageInternAppendResources (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (machine : State) (frontier atom : Word) (limit reserve : Nat) : Prop where
  projection : FullImageExecutionPre image semantic (setReg machine .cx frontier) limit reserve
  savedFrontier : loadWord machine .ss (machine.regs .sp+2)=frontier
  savedAtom : loadWord machine .ss (machine.regs .sp)=atom

theorem FullImageInternSearchResources.append_push {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {frontier : Word}
    {limit reserve childReserve : Nat}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (covered : 2+childReserve≤reserve) :
    FullImageInternAppendResources image semantic (execute (.push (.reg .ax)) 1 before)
      frontier (before.regs .ax) limit childReserve := by
  have pushed := fullImage_register_push_execution_resources .ax (by decide) compiled pre.projection covered
  have commutes : execute (.push (.reg .ax)) 1 (setReg before .cx frontier)=
      setReg (execute (.push (.reg .ax)) 1 before) .cx frontier := by
    simp [execute,readOperand,setReg,setIp,storeWord,setMemory]
    funext reg
    split <;> split <;> simp_all
  rw [commutes] at pushed
  have ss : before.segments .ss=0x7c0 := by
    change (setReg before .cx frontier).segments .ss=0x7c0
    rw [pre.projection.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have roomLower : 512+reserve≤(before.regs .sp).toNat := pre.projection.room.lower
  have lower : 2≤(before.regs .sp).toNat := by omega
  have upper : (before.regs .sp).toNat+1<32768 := pre.projection.room.upper
  have offset : (execute (.push (.reg .ax)) 1 before).regs .sp+2=before.regs .sp := by
    change before.regs .sp-2+2=before.regs .sp
    apply BitVec.eq_of_toNat_eq
    have := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,show (2 : Word).toNat=2 by decide];omega
  refine ⟨pushed,?_,fullImage_register_push_saved .ax (by decide) before⟩
  rw [offset]
  exact (fullImage_register_push_caller_word .ax (by decide) ss lower upper (by omega) upper).trans pre.saved

theorem FullImageInternAppendResources.readonly_frame {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before out : State} {frontier atom : Word}
    {limit reserve : Nat} (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before frontier atom limit reserve)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments)
    (bp : out.regs .bp=before.regs .bp) (sp : out.regs .sp=before.regs .sp)
    (bx : out.regs .bx=before.regs .bx) (direction : out.flags.direction=before.flags.direction) :
    FullImageInternAppendResources image semantic out frontier atom limit reserve := by
  have projected := pre.projection.scratch_readonly (out := setReg out .cx frontier) compiled memory segments rfl bp sp bx direction
  exact ⟨projected,by simpa only [loadWord,memory,segments,sp] using pre.savedFrontier,
    by simpa only [loadWord,memory,segments,sp] using pre.savedAtom⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageInternSearchResources.append_push
#print axioms SlispCompiler.Correctness.FullImageInternAppendResources.readonly_frame
