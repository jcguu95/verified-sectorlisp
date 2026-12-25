import SlispCompiler.Correctness.FullImagePrintRuntimeProvenance

/- Existing printer site certificates apply to the actual full-image RAM view.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_print_runtime_site_decode {image : Image} {st : State}
    {site width : Nat} {instruction : RuntimeCore.Instruction}
    (window : RuntimeOriginalWindowLoaded image st site width)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 site) (short : width≤6) (bound : site+width≤Binary.bytes.length)
    (certificate : ∀ suffix : List Nat,RuntimeCore.decode
      ((List.range width).map (fun i => binaryByte (site+i))++suffix)=some (instruction,width)) :
    RuntimeCore.decode (fetch st)=some (instruction,width) := by
  have fetched := fetch_runtimeOriginalWindow_prefix window cs entry short bound
  have decoded := certificate ((fetch st).drop width)
  rw [←fetched,List.take_append_drop] at decoded
  exact decoded

theorem fullImage_print_runtime_site_step (auxiliary : Bool) {image : Image} {st : State}
    {site width : Nat} {instruction : RuntimeCore.Instruction}
    (window : RuntimeOriginalWindowLoaded image st site width)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 site) (short : width≤6) (bound : site+width≤Binary.bytes.length)
    (certificate : ∀ suffix : List Nat,RuntimeCore.decode
      ((List.range width).map (fun i => binaryByte (site+i))++suffix)=some (instruction,width)) :
    RuntimeCore.stepWithAuxiliary auxiliary st=some (RuntimeCore.execute auxiliary instruction width st) := by
  have decoded := fullImage_print_runtime_site_decode window cs entry short bound certificate
  simp [RuntimeCore.stepWithAuxiliary,decoded]

theorem fullCompile_print_list_site_step (site : PrintListSite) (auxiliary : Bool)
    {text : String} {image : Image} {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (printListSiteOffset site)) :
    RuntimeCore.stepWithAuxiliary auxiliary st=some (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st) := by
  apply fullImage_print_runtime_site_step auxiliary
    (fullCompile_print_body_originalWindow compiled loaded
      (by cases site <;> exact Or.inl ⟨by decide,by decide⟩)) cs entry
    (by cases site <;> decide) (by rw [Binary.size];cases site <;> decide)
  exact print_list_site_certificate site

theorem fullCompile_print_list_site_actual (site : PrintListSite)
    {text : String} {image : Image} {st out : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (printListSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary,out=RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st := by
  have decoded := fullImage_print_runtime_site_decode
    (fullCompile_print_body_originalWindow compiled loaded
      (by cases site <;> exact Or.inl ⟨by decide,by decide⟩)) cs entry
    (by cases site <;> decide) (by rw [Binary.size];cases site <;> decide) (print_list_site_certificate site)
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (fullCompile_print_list_site_step site auxiliary compiled loaded cs entry))⟩

theorem fullCompile_print_atom_site_step (site : PrintAtomSite) (auxiliary : Bool)
    {text : String} {image : Image} {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (notPatchedTest : site≠.pointerTest) (notPatchedBranch : site≠.listBranch) :
    RuntimeCore.stepWithAuxiliary auxiliary st=some (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) := by
  have region : (122≤printAtomSiteOffset site ∧ printAtomSiteOffset site+printAtomSiteLength site≤170) ∨
      (174≤printAtomSiteOffset site ∧ printAtomSiteOffset site+printAtomSiteLength site≤180) := by
    cases site <;> simp_all [printAtomSiteOffset,printAtomSiteLength]
  apply fullImage_print_runtime_site_step auxiliary (fullCompile_print_body_originalWindow compiled loaded region) cs entry
    (by cases site <;> decide) (by rw [Binary.size];cases site <;> decide)
  exact print_atom_site_certificate site

theorem fullCompile_print_list_site_bios_execution (site : PrintListSite) (auxiliary : Bool) (world : BiosWorld)
    {text : String} {image : Image} {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (printListSiteOffset site)) :
    RuntimeCore.Steps 1 st (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st) ∧
    ArchitectureCore.Steps 1 st (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st) ∧
    SectorLisp.X86.BiosExecution 1 st (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st) world world [] := by
  have cpu : RuntimeCore.Steps 1 st (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) st) :=
    .succ ⟨auxiliary,fullCompile_print_list_site_step site auxiliary compiled loaded cs entry⟩ (.zero _)
  exact ⟨cpu,ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world⟩

theorem fullCompile_print_runtime_call_cpu (site : PrintRuntimeCallSite)
    {text : String} {image : Image} {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 site.offset) :
    RuntimeCore.Step st (nativeNearCallState st site.offset site.target) :=
  native_nearCall_target_cpu (fullCompile_print_runtime_call_loaded site compiled loaded) cs
    (by cases site <;> decide) entry

theorem fullCompile_print_atom_site_bios_execution (site : PrintAtomSite) (auxiliary : Bool) (world : BiosWorld)
    {text : String} {image : Image} {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (notPatchedTest : site≠.pointerTest) (notPatchedBranch : site≠.listBranch) :
    RuntimeCore.Steps 1 st (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) ∧
    ArchitectureCore.Steps 1 st (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) ∧
    SectorLisp.X86.BiosExecution 1 st (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) world world [] := by
  have cpu : RuntimeCore.Steps 1 st (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) st) :=
    .succ ⟨auxiliary,fullCompile_print_atom_site_step site auxiliary compiled loaded cs entry notPatchedTest notPatchedBranch⟩ (.zero _)
  exact ⟨cpu,ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world⟩

end SlispCompiler.Correctness
