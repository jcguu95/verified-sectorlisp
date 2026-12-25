import SlispCompiler.Correctness.FullImageAssocCode
import SectorLisp.X86.BiosExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual full compiler bytes determine the original CPU decoder at all
Assoc sites. This proof does not claim all ArchitectureCore steps are CPU. -/
theorem fullCompile_assoc_site_cpu {text : String} {image : Image} {st : State}
    (site : AssocSite) (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (assocSiteOffset site)) :
    FullCore.step st=some (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st) := by
  have window := fullCompile_assoc_originalWindow compiled runtime
    (offset:=assocSiteOffset site) (length:=assocSiteLength site) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by cases site <;> decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := assoc_site_certificate site ((fetch st).drop (assocSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  simp [FullCore.step,decoded]

theorem fullImage_assoc_runtime_readonly {image : Image} {before after : State}
    (runtime : RuntimePatchesLoaded image before) (memory : after.memory=before.memory) :
    RuntimePatchesLoaded image after := by
  intro i byte member;rw [memory];exact runtime i byte member

/-- CPU-only trace for the actual four loop sites,with compiler RAM provenance. -/
theorem fullCompile_assoc_loop_cpu {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=376) :
    FullCore.Steps 4 st (assoc4 st) := by
  have firstCode : RuntimePatchesLoaded image (assoc1 st) := fullImage_assoc_runtime_readonly runtime rfl
  have secondCode : RuntimePatchesLoaded image (assoc2 st) := fullImage_assoc_runtime_readonly runtime rfl
  have thirdCode : RuntimePatchesLoaded image (assoc3 st) := fullImage_assoc_runtime_readonly runtime rfl
  have firstIp : (assoc1 st).ip=378 := by
    simp [assoc1,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp,entry]
  have secondIp : (assoc2 st).ip=380 := by
    simp [assoc2,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp,firstIp]
  have thirdIp : (assoc3 st).ip=381 := by simp [assoc3,assocSiteInstruction,FullCore.execute,setIp,secondIp]
  exact .succ (fullCompile_assoc_site_cpu .head compiled runtime cs entry)
    (.succ (fullCompile_assoc_site_cpu .tail compiled firstCode cs firstIp)
      (.succ (fullCompile_assoc_site_cpu .compare compiled secondCode cs secondIp)
        (.succ (fullCompile_assoc_site_cpu .branch compiled thirdCode cs thirdIp) (.zero _))))

/-- CPU-only hit suffix includes actual RET,with no BIOS service annotation. -/
theorem fullCompile_assoc_finish_cpu {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=383) :
    FullCore.Steps 3 st (assocFinish3 st) := by
  have firstCode : RuntimePatchesLoaded image (assocFinish1 st) := fullImage_assoc_runtime_readonly runtime rfl
  have secondCode : RuntimePatchesLoaded image (assocFinish2 st) := fullImage_assoc_runtime_readonly runtime rfl
  have firstIp : (assocFinish1 st).ip=385 := by
    simp [assocFinish1,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,setIp,byteAluData,entry]
  have secondIp : (assocFinish2 st).ip=387 := by
    simp [assocFinish2,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp,firstIp]
  exact .succ (fullCompile_assoc_site_cpu .skip compiled runtime cs entry)
    (.succ (fullCompile_assoc_site_cpu .value compiled firstCode cs firstIp)
      (.succ (fullCompile_assoc_site_cpu .ret compiled secondCode cs secondIp) (.zero _)))

theorem fullImage_assoc_full_cpu_bios {count : Nat} {before after : State}
    (cpu : FullCore.Steps count before after) (world : BiosWorld) :
    SectorLisp.X86.BiosExecution count before after world world [] :=
  bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift cpu)) world

end SlispCompiler.Correctness
