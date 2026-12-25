import SlispCompiler.Correctness.FullImageGetTokenSourceEntryResources
import SlispCompiler.Correctness.FullImageLiteralRuntimeSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual original READ CALL and compiler patch BIOS prefix.
Aided by Muse Spark and Codex. -/
theorem runtimeOriginalWindow_getObjectTokenCall_runtime_step {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 182 3)
    (cs : machine.segments .cs =
      BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 182) :
    RuntimeCore.Step machine (getObjectTokenCall machine) := by
  have consumed := fetch_runtimeOriginalWindow_prefix loaded cs entry
    (by decide) (by rw [Binary.size]; decide)
  have decoded := get_object_token_call_certificate ((fetch machine).drop 3)
  rw [← consumed,List.take_append_drop] at decoded
  refine ⟨false,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded,getObjectTokenCall,
    getObjectTokenCallInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute]

/-- Actual raw182 CALL/patch86 have a genuine two-step RuntimeCore/BIOS
trace at the SAME original-resource/queue/saved-word native label9 endpoint. -/
theorem fullCompile_getToken_source_entry_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      RuntimeCore.Steps 2 machine (fullImageGetTokenPatchedAfter machine target) ∧
      SectorLisp.X86.BiosExecution 2 machine (fullImageGetTokenPatchedAfter machine target) world world [] ∧
      FullImageExecutionPre image semantic (fullImageGetTokenPatchedAfter machine target) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageGetTokenPatchedAfter machine target) world cursor ∧
      loadWord (getObjectTokenCall machine) .ss ((getObjectTokenCall machine).regs .sp) = 185 ∧
      (fullImageGetTokenPatchedAfter machine target).ip = BitVec.ofNat 16 target ∧
      loadWord (fullImageGetTokenPatchedAfter machine target) .ds 0xfffc = loadWord machine .ds 0xfffc := by
  obtain ⟨target,found,_,_,runtimeAfter,_,_⟩ := fullCompile_getToken_native_entry compiled pre
  obtain ⟨actual,actualFound,_,resources,queue,word,ip,boundary⟩ := fullCompile_getToken_source_entry_resources compiled pre keyboard
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have first := runtimeOriginalWindow_getObjectTokenCall_runtime_step
    (fullCompile_getObjectTokenCall_originalWindow compiled pre.toFullImageCallPre.runtimeWrites)
    pre.toFullImageCallPre.codeSegment pre.entry
  have cs : (getObjectTokenCall machine).segments .cs = BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = _;exact pre.toFullImageCallPre.codeSegment
  have callIp : (getObjectTokenCall machine).ip = BitVec.ofNat 16 86 := by
    simp [getObjectTokenCall,SectorLisp.X86.execute,setReg,setIp,pre.entry]
  have decoded := patchedRuntime_selectedPatch_decode (offset := 86) (length := 4) (label := 9) (target := target)
    (fullCompile_runtimeBuiltShape compiled) (fullCompile_loaderCertificate compiled).runtimeUnique runtimeAfter cs callIp found
    (by decide) (by decide) (by intro runtime index built indexBound;exact buildRuntime_getTokenPatch_getElem? found built (by omega))
  have second : RuntimeCore.Step (getObjectTokenCall machine) (fullImageGetTokenPatchedAfter machine target) :=
    ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
      ⟨.base (.jumpRelative (BitVec.ofNat 16 (target+65536-(86+3)))),3,decoded,.base false _ 3 _⟩
  have run : RuntimeCore.Steps 2 machine (fullImageGetTokenPatchedAfter machine target) := .succ first (.succ second (.zero _))
  exact ⟨target,found,run,bios_execution_base_steps run world,resources,queue,word,ip,boundary⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_getObjectTokenCall_runtime_step
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_entry_bios
