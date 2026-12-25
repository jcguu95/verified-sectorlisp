import SlispCompiler.Correctness.FullImageCallPre
import SlispCompiler.Correctness.FullImageFreshGcPrefix
import SlispCompiler.Correctness.FullRemainingPatchedRuntime
import SectorLisp.X86.GetObjectTokenPrelude

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The real READ call at raw182 is outside all compiler patch intervals.
This is a local original-byte window, not the false legacy assertion that the
whole unpatched runtime is loaded in CS. -/
theorem buildRuntime_getObjectTokenCall_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 182 ≤ index) (upper : index < 185) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_getObjectTokenCall_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 182 3 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_getObjectTokenCall_value built
    (index := 182+i) (by omega) (by omega)
  have listSelected : runtime.toList[182+i]? =
      some (binaryByte (182+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (182+i),182+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (182+i) (BitVec.ofNat 8 (binaryByte (182+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

/-- Decoder bridge for READ's actual raw182 CALL under the compiler's
execution segment and local original-byte provenance. -/
theorem runtimeOriginalWindow_getObjectTokenCall_step {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 182 3)
    (cs : machine.segments .cs =
      BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 182) :
    ArchitectureCore.Step machine (getObjectTokenCall machine) := by
  have consumed := fetch_runtimeOriginalWindow_prefix loaded cs entry
    (by decide) (by rw [Binary.size]; decide)
  have decoded := get_object_token_call_certificate ((fetch machine).drop 3)
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  refine ⟨false,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded,getObjectTokenCall,
    getObjectTokenCallInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute]

/-- Full-image READ caller contract.  In particular, raw182 is original code,
raw86 is a patched jump, and its destination is native label 9. -/
structure FullImageGetTokenCallerPre (image : Image)
    (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop extends
    FullImageCallPre image semantic machine limit reserve environment where
  entry : machine.ip = BitVec.ofNat 16 182
  callReserve : 2 ≤ reserve

def fullImageGetTokenPatchedAfter (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false
    (.jumpRelative (BitVec.ofNat 16 (target+65536-(86+3)))) 3
    (getObjectTokenCall machine)

private theorem architectureSteps_two {before middle after : State}
    (first : ArchitectureCore.Step before middle)
    (second : ArchitectureCore.Step middle after) :
    ArchitectureCore.Steps 2 before after :=
  .succ first (.succ second (.zero _))

/-- READ's genuine raw182 CALL saves return185, reaches patched raw86, and
the compiler-resolved jump reaches native label 9 in the next architecture
step.  No raw88 legacy-loop premise or successful token result is assumed. -/
theorem fullCompile_getToken_native_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve
      environment) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 2 machine
        (fullImageGetTokenPatchedAfter machine target) ∧
      loadWord (getObjectTokenCall machine) .ss
        ((getObjectTokenCall machine).regs .sp) = BitVec.ofNat 16 185 ∧
      RuntimePatchesLoaded image (getObjectTokenCall machine) ∧
      CodeBytesLoaded image (getObjectTokenCall machine) ∧
      PatchedRuntimeCodeLoaded image (getObjectTokenCall machine) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 86) (length := 4) (label := 9) built (by simp)
  have firstWindow := fullCompile_getObjectTokenCall_originalWindow compiled
    pre.toFullImageCallPre.runtimeWrites
  have first := runtimeOriginalWindow_getObjectTokenCall_step firstWindow
    pre.toFullImageCallPre.codeSegment pre.entry
  have sp2Nat : (machine.regs .sp-2).toNat =
      (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 (by
      have := pre.toFullImageCallPre.room.lower
      omega)
  have ss : machine.segments .ss = 0x7c0 := by
    simpa [addresses.dataSegment] using
      pre.toFullImageCallPre.stackSegment
  have upper : (machine.regs .sp-2).toNat+1 < 32768 := by
    rw [sp2Nat]
    have := pre.toFullImageCallPre.room.upper
    omega
  let callNext := setIp machine (machine.ip+3)
  let callBefore := setReg callNext .sp (machine.regs .sp-2)
  have runtimeBefore : RuntimePatchesLoaded image callBefore := by
    simpa [RuntimePatchesLoaded,callBefore,callNext,setReg,setIp] using
      pre.toFullImageCallPre.runtimeWrites
  have runtimeStore := runtimeBefore.fullImage_stack_store compiled
    (st := callBefore) (offset := machine.regs .sp-2)
    (value := callNext.ip)
    (by simpa [callBefore,callNext,setReg,setIp] using ss) upper
  have runtimeAfter : RuntimePatchesLoaded image
      (getObjectTokenCall machine) := by
    simpa [RuntimePatchesLoaded,getObjectTokenCall,SectorLisp.X86.execute,
      callBefore,callNext,setReg,setIp] using runtimeStore
  have codeBefore : CodeBytesLoaded image callBefore := by
    simpa [CodeBytesLoaded,callBefore,callNext,setReg,setIp] using
      pre.toFullImageCallPre.nativeCode
  have codeStore := codeBefore.fullImage_stack_store compiled
    (st := callBefore) (offset := machine.regs .sp-2)
    (value := callNext.ip)
    (by simpa [callBefore,callNext,setReg,setIp] using ss) upper
  have codeAfter : CodeBytesLoaded image (getObjectTokenCall machine) := by
    simpa [CodeBytesLoaded,getObjectTokenCall,SectorLisp.X86.execute,
      callBefore,callNext,setReg,setIp] using codeStore
  have patchedBefore : PatchedRuntimeCodeLoaded image callBefore := by
    simpa [PatchedRuntimeCodeLoaded,PatchedRuntimeView,callBefore,callNext,
      setReg,setIp] using pre.toFullImageCallPre.patchedRuntime
  have layoutBefore : FullImageDataStackWordLayout callBefore
      (machine.regs .sp-2) := by
    refine ⟨?_,?_,?_,upper⟩
    · simpa [callBefore,callNext,setReg,setIp,addresses.dataSegment] using
        pre.toFullImageCallPre.dataSegment
    · simpa [callBefore,callNext,setReg,setIp] using ss
    · rw [sp2Nat]
      have := pre.toFullImageCallPre.room.lower
      have := pre.callReserve
      omega
  have patchedStore := patchedBefore.fullImage_stack_store compiled
    (st := callBefore) (offset := machine.regs .sp-2)
    (value := callNext.ip) layoutBefore.ss layoutBefore.upper
  have patchedAfter : PatchedRuntimeCodeLoaded image
      (getObjectTokenCall machine) := by
    simpa [PatchedRuntimeCodeLoaded,PatchedRuntimeView,getObjectTokenCall,
      SectorLisp.X86.execute,callBefore,callNext,setReg,setIp] using
      patchedStore
  have csAfter : (getObjectTokenCall machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [getObjectTokenCall,SectorLisp.X86.execute,storeWord,setMemory,
      setReg,setIp] using pre.toFullImageCallPre.codeSegment
  have ipAfter : (getObjectTokenCall machine).ip = BitVec.ofNat 16 86 := by
    simp [getObjectTokenCall,SectorLisp.X86.execute,setReg,setIp,pre.entry]
  have second := patchedRuntime_selectedPatch_step
    (offset := 86) (length := 4) (label := 9) (target := target)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (loaded := runtimeAfter) (cs := csAfter) (ip := ipAfter)
    (found := found) (lengthBound := by decide) (runtimeBound := by decide)
    (pointwise := by
      intro runtime index built indexBound
      exact buildRuntime_getTokenPatch_getElem? found built (by omega))
  refine ⟨target,found,architectureSteps_two first ?_,?_,runtimeAfter,
    codeAfter,patchedAfter⟩
  · simpa [fullImageGetTokenPatchedAfter] using second
  · exact get_object_token_call_return_word pre.entry

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_getObjectTokenCall_value
#print axioms SlispCompiler.Correctness.fullCompile_getObjectTokenCall_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_getObjectTokenCall_step
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_entry
