import SlispCompiler.Correctness.FullImagePairlisFiniteUniformEvents
import SlispCompiler.Correctness.FullImageNativeCons14SourceCpuEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_pairlis_site_cpu {text : String} {image : Image} {st : State}
    (site : PairlisSite) (auxiliary : Bool)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site)) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (pairlisSiteInstruction site) (pairlisSiteLength site) st) := by
  have window := fullCompile_pairlis_originalWindow compiled runtime
    (offset := pairlisSiteOffset site) (length := pairlisSiteLength site) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by cases site <;> decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := pairlis_site_certificate site ((fetch st).drop (pairlisSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

theorem fullCompile_pairlis_dispatch_site_cpu {text : String} {image : Image} {st : State}
    (site : PairlisDispatchSite) (auxiliary : Bool)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (pairlisDispatchSiteOffset site)) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (pairlisDispatchSiteInstruction site) 2 st) := by
  have window := fullCompile_pairlisDispatch_originalWindow compiled runtime
    (offset := pairlisDispatchSiteOffset site) (length := 2) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := pairlis_dispatch_site_certificate site ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

open SectorLisp.Intel8086

theorem fullCompile_pairlis_first_cons_call_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 355) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch := by
  exact fullImageConsOriginal_cpu_step (instruction := .callRelative 0xff8a) (length := 3)
    (fullCompile_pairlis_originalWindow compiled runtime (offset := 355) (length := 3) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix;rfl)


/-- The actual post-CALL stack contains raw358 and both execution cursors
point to raw240; none of these values is an input contract. -/

theorem fullCompile_pairlis_env_xchg_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 359) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch := by
  exact fullCompile_pairlis_site_cpu .environment false compiled runtime cs entry

theorem fullCompile_pairlis_second_cons_call_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 360) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch := by
  exact fullCompile_pairlis_site_cpu .secondCons false compiled runtime cs entry


/-- The actual post-CALL stack contains raw363 and both execution cursors
point to raw240; none of these values is an input contract. -/

theorem fullCompile_pairlis_repeat_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=365) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisRepeatReturned profiles before).bus.machine.arch :=
  fullCompile_pairlis_site_cpu .repeat false compiled runtime cs entry

theorem fullImage_pairlis_env_xchg_fresh_returned_cpu (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x92) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x92 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 146 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.xchgReg .ax .dx)))),1) := by rw [fetched]; rfl
  exact fullImageCons_base_cpu decoded

open SectorLisp.Intel8086
theorem fullCompile_pairlis_restore_tail_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=364) :
    RuntimeCore.Step before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch := by
  exact fullCompile_pairlis_site_cpu .restoreTail false compiled runtime cs entry
end SlispCompiler.Correctness
