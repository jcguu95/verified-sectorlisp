import SlispCompiler.Correctness.FullImageNativeDispatchTreeBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNodeLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_dispatch_tree_live_bios_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {items subtreeCode outerBefore outerAfter : List Asm} {external : List (Nat × Nat)} {fuel start : Nat} {nodes : List Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (tree : Full.dispatchTree fuel nodes=.ok subtreeCode)
    (occurs : items=outerBefore++subtreeCode++outerAfter)
    (assembled : assemble image.layout items external=.ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length≤65536)
    (nodesBound : ∀ node,node∈nodes → node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (found : lookupLabel image.labels (Full.dispatchLabel nodes)=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageNativeDispatchResult image (fullImageNativeWordSearch fuel nodes (before.bus.machine.arch.regs .ax)) final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  induction fuel generalizing nodes subtreeCode outerBefore outerAfter before start with
  | zero => simp [Full.dispatchTree] at tree
  | succ fuel ih =>
    by_cases empty : nodes=[]
    · subst nodes
      have label : lookupLabel image.labels 5=.ok start := found
      exact ⟨before,0,[],.refl _,.zero _,SectorLisp.X86.BiosExecution.zero _ world,⟨start,label,entry⟩,pre,rfl,rfl,rfl,fun offset => rfl,
        ready.fresh queue (next.trans entry.symm)⟩
    · have positive : 0<nodes.length := by
        cases nodes with
        | nil => exact False.elim (empty rfl)
        | cons head tail => simp
      obtain ⟨pivot,left,right,leftCode,rightCode,site,body,leftTarget,rightTarget,leftEq,split,labelEq,leftTree,rightTree,
        leftOccurs,rightOccurs,siteFound,bodyFound,leftFound,rightFound,bound,block,route⟩ :=
        fullCompile_dispatchSubtree_head_loaded positive tree occurs assembled codeBound code
      have same : start=site := by rw [labelEq,siteFound] at found;exact (Except.ok.inj found).symm
      subst start
      obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,headCommon,headWords,headQuiet⟩ :=
        fullImage_native_node_routes_live_bios_events world profiles haltProfile waitProfile pre  block route cs fixed bound entry queue next platform ready
      have headRegs : middle.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [headArch];rfl
      have headSegments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [headArch];rfl
      have headMemory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [headArch];rfl
      have headCode : CodeBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [headMemory];exact code i byte member
      have headCS : middle.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [headSegments];exact cs
      have headFixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [headSegments];exact fixed
      have headReady : FullImageNativeEventReady middle middle := {headQuiet.toNativeReady with inputs := rfl}
      have pivotMember : pivot∈nodes := List.mem_of_mem_drop (by rw [split];simp)
      cases zero : (nativeDispatchNodeAfterCmp pivot before.bus.machine.arch).flags.zero
      · have wordNe : before.bus.machine.arch.regs .ax≠BitVec.ofNat 16 (32768+4*pivot) := by
          intro equal;have contrary := (nativeDispatchNode_cmp_zero pivot before.bus.machine.arch).mpr equal
          change (nativeDispatchNodeAfterCmp pivot before.bus.machine.arch).flags.zero=true at contrary
          rw [zero] at contrary;cases contrary
        cases carry : (nativeDispatchNodeAfterCmp pivot before.bus.machine.arch).flags.carry
        · have wordGreater : ¬(before.bus.machine.arch.regs .ax).toNat<(BitVec.ofNat 16 (32768+4*pivot)).toNat := by
            intro less;have contrary := (nativeDispatchNode_cmp_carry pivot before.bus.machine.arch).mpr less
            change (nativeDispatchNodeAfterCmp pivot before.bus.machine.arch).flags.carry=true at contrary
            rw [carry] at contrary;cases contrary
          have headIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 rightTarget := by
            rw [headArch];simp only [fullImageNativeNodeTarget,zero,carry,Bool.false_eq_true,ite_false];rfl
          have headNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 rightTarget := headQuiet.cursor.trans headIP
          have childBound : ∀ node,node∈right → node<image.initialHeap.size := by
            intro node member;exact nodesBound node (List.mem_of_mem_drop (by rw [split];simp [member]))
          obtain ⟨final,tailCount,tailEvents,tailRun,tailCore,tailBios,result,common,regs,segments,memory,words,quiet⟩ :=
            ih rightTree rightOccurs childBound headCommon  headCode headCS headFixed rightFound headIP headQuiet.queue headNext headReady
          have search : fullImageNativeWordSearch (fuel+1) nodes (before.bus.machine.arch.regs .ax)=
              fullImageNativeWordSearch fuel right (middle.bus.machine.arch.regs .ax) := by
            rw [headRegs];simp only [fullImageNativeWordSearch,split,wordNe,ite_false,wordGreater]
          have finalReady := headQuiet.toNativeReady.trans quiet.toNativeReady
          exact ⟨final,_,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,SectorLisp.X86.bios_execution_append headBios tailBios,
            by rw [search];exact result,common,regs.trans headRegs,segments.trans headSegments,memory.trans headMemory,
            fun offset => (words offset).trans (headWords offset),finalReady.fresh quiet.queue quiet.cursor⟩
        · have wordLess : (before.bus.machine.arch.regs .ax).toNat<(BitVec.ofNat 16 (32768+4*pivot)).toNat :=
            (nativeDispatchNode_cmp_carry pivot before.bus.machine.arch).mp carry
          have headIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 leftTarget := by
            rw [headArch];simp only [fullImageNativeNodeTarget,zero,carry,Bool.false_eq_true,ite_false,ite_true];rfl
          have headNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 leftTarget := headQuiet.cursor.trans headIP
          have childBound : ∀ node,node∈left → node<image.initialHeap.size := by
            intro node member
            rw [leftEq] at member
            exact nodesBound node (List.mem_of_mem_take member)
          obtain ⟨final,tailCount,tailEvents,tailRun,tailCore,tailBios,result,common,regs,segments,memory,words,quiet⟩ :=
            ih leftTree leftOccurs childBound headCommon  headCode headCS headFixed leftFound headIP headQuiet.queue headNext headReady
          have search : fullImageNativeWordSearch (fuel+1) nodes (before.bus.machine.arch.regs .ax)=
              fullImageNativeWordSearch fuel left (middle.bus.machine.arch.regs .ax) := by
            rw [headRegs];simp only [fullImageNativeWordSearch,split,← leftEq,wordNe,ite_false,wordLess,ite_true]
          have finalReady := headQuiet.toNativeReady.trans quiet.toNativeReady
          exact ⟨final,_,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,SectorLisp.X86.bios_execution_append headBios tailBios,
            by rw [search];exact result,common,regs.trans headRegs,segments.trans headSegments,memory.trans headMemory,
            fun offset => (words offset).trans (headWords offset),finalReady.fresh quiet.queue quiet.cursor⟩
      · have wordEqual : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*pivot) :=
          (nativeDispatchNode_cmp_zero pivot before.bus.machine.arch).mp zero
        have search : fullImageNativeWordSearch (fuel+1) nodes (before.bus.machine.arch.regs .ax)=some pivot := by
          simp [fullImageNativeWordSearch,split,wordEqual]
        have headIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 body := by
          rw [headArch];simp only [fullImageNativeNodeTarget,zero,ite_true];rfl
        have result : FullImageNativeDispatchResult image (some pivot) middle.bus.machine.arch :=
          ⟨body,image.initialHeap[pivot]'(nodesBound pivot pivotMember),bodyFound,imageHeap_lookup_source (nodesBound pivot pivotMember),headIP⟩
        exact ⟨middle,_,headEvents,headRun,headCore,headBios,by rw [search];exact result,headCommon,headRegs,headSegments,headMemory,headWords,headQuiet⟩

end SlispCompiler.Correctness
