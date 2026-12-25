import SlispCompiler.Correctness.FullNativeDispatchSemantic
import SlispCompiler.Correctness.FullRuntimeOriginalWindow
import SectorLisp.X86.EvalCellHeader

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The seven bytes consumed by the first evaluator-cell header lie just
    beyond the patched 409..414 entry and are untouched by every runtime
    patch.  This is deliberately local: the full runtime is not globally the
    historical `RuntimeCodeLoaded` image. -/
theorem buildRuntime_evalCellHeader_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 415 ≤ index) (upper : index < 422) :
    runtime[index]? = (Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evalCellHeader_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 415 ≤ index) (upper : index < 422) :
    runtime[index]? = some (binaryByte index) := by
  rw [buildRuntime_evalCellHeader_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte, selected]

/-- Successful compilation plus the actual patched-runtime loader invariant
    expose exactly the unpatched 415..421 header bytes. -/
theorem fullCompile_evalCellHeader_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 415 7 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 415 ≤ 415+i ∧ 415+i < 422 := by omega
  have selected := buildRuntime_evalCellHeader_value built
    indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[415+i]? =
      some (binaryByte (415+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (415+i),415+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (415+i,BitVec.ofNat 8 (binaryByte (415+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(binaryByte (415+i),415+i),zipped,rfl⟩
  exact loaded (415+i) (BitVec.ofNat 8 (binaryByte (415+i))) member

private theorem RuntimeOriginalWindowLoaded.memory_frame {image : Image}
    {before after : State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image before start count)
    (memory : after.memory = before.memory) :
    RuntimeOriginalWindowLoaded image after start count := by
  intro i inside
  rw [memory]
  exact loaded i inside

/-- Local-window version of the actual fixed-site step.  Only the first four
    header sites are admitted, so no global unpatched-runtime premise is
    manufactured. -/
theorem runtimeOriginalWindow_evalCellHeader_step {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 415 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (site : EvalCellSite)
    (header : site = .expression ∨ site = .operator ∨
      site = .quoteCompare ∨ site = .arguments)
    (entry : machine.ip = BitVec.ofNat 16 (evalCellSiteOffset site)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (evalCellSiteInstruction site)
        (evalCellSiteLength site) machine) := by
  have siteWindow : RuntimeOriginalWindowLoaded image machine
      (evalCellSiteOffset site) (evalCellSiteLength site) := by
    rcases header with rfl | rfl | rfl | rfl
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 0) (kept := 1) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 1) (kept := 1) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 2) (kept := 3) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 5) (kept := 2) (by omega)
  have consumed := fetch_runtimeOriginalWindow_prefix siteWindow cs entry
    (by cases site <;> simp [evalCellSiteLength])
    (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := eval_cell_site_certificate site
    ((fetch machine).drop (evalCellSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  refine ⟨false,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded]

/-- The actual full-image runtime executes XCHG415, LODSW416, CMP417 and
    MOV420 from the compiler-loaded bytes. -/
theorem fullCompile_evalCellHeader_steps {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 415) :
    ArchitectureCore.Steps 4 machine (evalCell4 machine) ∧
    (evalCell4 machine).ip = BitVec.ofNat 16 422 ∧
    RuntimeOriginalWindowLoaded image (evalCell4 machine) 415 7 := by
  have window := fullCompile_evalCellHeader_originalWindow compiled loaded
  have window1 : RuntimeOriginalWindowLoaded image (evalCell1 machine) 415 7 :=
    window.memory_frame (by rfl)
  have window2 : RuntimeOriginalWindowLoaded image (evalCell2 machine) 415 7 :=
    window.memory_frame (by rfl)
  have window3 : RuntimeOriginalWindowLoaded image (evalCell3 machine) 415 7 :=
    window.memory_frame (by rfl)
  have cs1 : (evalCell1 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have cs2 : (evalCell2 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have cs3 : (evalCell3 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have ip1 : (evalCell1 machine).ip = BitVec.ofNat 16 416 := by
    change machine.ip + 1 = 416
    rw [entry]
    rfl
  have ip2 : (evalCell2 machine).ip = BitVec.ofNat 16 417 := by
    change (evalCell1 machine).ip + 1 = 417
    rw [ip1]
    rfl
  have ip3 : (evalCell3 machine).ip = BitVec.ofNat 16 420 := by
    change (evalCell2 machine).ip + 3 = 420
    rw [ip2]
    rfl
  have first := runtimeOriginalWindow_evalCellHeader_step window cs
    .expression (Or.inl rfl) entry
  have second := runtimeOriginalWindow_evalCellHeader_step window1 cs1
    .operator (Or.inr (Or.inl rfl)) ip1
  have third := runtimeOriginalWindow_evalCellHeader_step window2 cs2
    .quoteCompare (Or.inr (Or.inr (Or.inl rfl))) ip2
  have fourth := runtimeOriginalWindow_evalCellHeader_step window3 cs3
    .arguments (Or.inr (Or.inr (Or.inr rfl))) ip3
  have steps : ArchitectureCore.Steps 4 machine (evalCell4 machine) :=
    .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have finalIp : (evalCell4 machine).ip = BitVec.ofNat 16 422 := by
    change (evalCell3 machine).ip + 2 = 422
    rw [ip3]
    rfl
  exact ⟨steps,finalIp,window.memory_frame (by rfl)⟩

/-- Full-image counterpart of `EvalCellHeaderPost`: the code field is the
    genuine local original window, not the false global `RuntimeCodeLoaded`
    premise. -/
structure FullImageEvalCellHeaderPost (image : Image)
    (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeOriginalWindowLoaded image out 415 7
  entry : out.ip = BitVec.ofNat 16 422
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  quoteFlag : out.flags.zero =
    ((encodePtr function - BitVec.ofNat 16 12) == 0)
  argumentWord : out.regs .di = encodePtr arguments
  argumentBound : PtrInHeap semantic.data.next arguments
  frame : EvalCellFrame before out

/-- Semantic cell fetch and the actual compiler-loaded four-step header agree
    on operator and argument identities. -/
theorem fullCompile_evalCellHeader_execution {text : String} {image : Image}
    {semantic : AssemblyLisp.EvalState} {machine : State}
    {address : Nat} {function arguments : Ptr}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 415)
    (rep : EvalMemoryRep semantic machine)
    (cell : AssemblyLisp.fetch semantic (.cell address) =
      some (function,arguments))
    (expressionWord : machine.regs .ax = encodePtr (.cell address))
    (forward : machine.flags.direction = false) :
    ArchitectureCore.Steps 4 machine (evalCell4 machine) ∧
    FullImageEvalCellHeaderPost image semantic machine (evalCell4 machine)
      function arguments := by
  have words := assembly_fetch_words rep cell
  have reads := eval_cell_header_reads forward
  have trace := fullCompile_evalCellHeader_steps compiled runtime cs entry
  have functionWord : (evalCell4 machine).regs .ax = encodePtr function := by
    rw [reads.1,expressionWord]
    exact words.2.1
  have argumentWord : (evalCell4 machine).regs .di = encodePtr arguments := by
    rw [reads.2.2,expressionWord]
    exact words.2.2
  have quoteFlag : (evalCell4 machine).flags.zero =
      ((encodePtr function - BitVec.ofNat 16 12) == 0) := by
    change ((loadWord machine .ds (machine.regs .ax) -
      BitVec.ofNat 16 12) == 0) = _
    rw [expressionWord,words.2.1]
  exact ⟨trace.1,
    ⟨eval_cell_header_eval_memory rep,trace.2.2,trace.2.1,functionWord,
      words.1.1,quoteFlag,argumentWord,words.1.2,
      eval_cell_header_frame machine⟩⟩

private theorem architectureSteps_append {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

/-- Composition point for r33: any actual fifteen-step route that reaches
    raw415 can append the compiler-loaded four-step evaluator header once the
    semantic representation and runtime loader facts are supplied. -/
theorem fullCompile_runtime415_evalCellHeader_compose {text : String}
    {image : Image} {before machine : State}
    {semantic : AssemblyLisp.EvalState} {address : Nat}
    {function arguments : Ptr}
    (compiled : Full.compile text = .ok image)
    (prefixSteps : ArchitectureCore.Steps 15 before machine)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 415)
    (rep : EvalMemoryRep semantic machine)
    (cell : AssemblyLisp.fetch semantic (.cell address) =
      some (function,arguments))
    (expressionWord : machine.regs .ax = encodePtr (.cell address))
    (forward : machine.flags.direction = false) :
    ArchitectureCore.Steps 19 before (evalCell4 machine) ∧
    FullImageEvalCellHeaderPost image semantic machine (evalCell4 machine)
      function arguments := by
  have header := fullCompile_evalCellHeader_execution compiled runtime cs entry
    rep cell expressionWord forward
  exact ⟨by simpa using architectureSteps_append prefixSteps header.1,header.2⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_evalCellHeader_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_evalCellHeader_value
#print axioms SlispCompiler.Correctness.fullCompile_evalCellHeader_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evalCellHeader_step
#print axioms SlispCompiler.Correctness.fullCompile_evalCellHeader_steps
#print axioms SlispCompiler.Correctness.fullCompile_evalCellHeader_execution
#print axioms SlispCompiler.Correctness.fullCompile_runtime415_evalCellHeader_compose
