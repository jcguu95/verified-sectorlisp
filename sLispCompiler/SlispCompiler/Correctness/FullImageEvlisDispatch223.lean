import SlispCompiler.Correctness.FullImageEvalApplicationPrelude429
import SlispCompiler.Correctness.FullPatchedRuntime
import SlispCompiler.Correctness.FullNativeLabel4Branch
import SlispCompiler.Correctness.FullNativeDispatchJump
import SectorLisp.X86.EvlisMachine
import SectorLisp.X86.EvlisPrelude
import SectorLisp.X86.RuntimeCallEntry

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The first Evlis dispatch bytes are outside all seven full-image patch
    intervals.  This is a local statement; it does not reconstruct the false
    legacy `RuntimeCodeLoaded` invariant. -/
theorem buildRuntime_evlisDispatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 223 ≤ index) (upper : index < 227) :
    runtime[index]? = (Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evlisDispatch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 223 ≤ index) (upper : index < 227) :
    runtime[index]? = some (binaryByte index) := by
  rw [buildRuntime_evlisDispatch_getElem? built lower upper]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_evlisDispatch_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 223 4 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_evlisDispatch_value built
    (index := 223+i) (by omega) (by omega)
  have listSelected : runtime.toList[223+i]? =
      some (binaryByte (223+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (223+i),223+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (223+i) (BitVec.ofNat 8 (binaryByte (223+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

private theorem RuntimeOriginalWindowLoaded.evlis_control_frame
    {image : Image} {before after : State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image before start count)
    (memory : after.memory = before.memory) :
    RuntimeOriginalWindowLoaded image after start count := by
  intro i inside
  rw [memory]
  exact loaded i inside

private theorem RuntimePatchesLoaded.evlis_control_frame
    {image : Image} {before after : State}
    (loaded : RuntimePatchesLoaded image before)
    (memory : after.memory = before.memory) :
    RuntimePatchesLoaded image after := by
  intro i byte member
  rw [memory]
  exact loaded i byte member

/-- A full-image recursive-call contract.  Runtime provenance and the code
    segment are parameterized by the compiled image; SS/ES retain their
    actual BIOS data-stack convention. -/
structure FullImageRuntimeCallPre (image : Image)
    (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  runtime : RuntimePatchesLoaded image machine
  nativeCode : CodeBytesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  codeSegment : machine.segments .cs =
    BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds =
    BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss = 0x7c0
  extraSegment : machine.segments .es = 0x7c0
  bx : machine.regs .bx = 2
  direction : machine.flags.direction = false
  room : RuntimeStackRoom semantic machine limit reserve
  environmentWord : machine.regs .dx = encodePtr environment
  environmentBound : PtrInHeap semantic.eval.data.next environment

/-- The additional resources needed by a recursive Evlis head call to pass
    the native label-4 stack guard.  The reserve accounts for the four bytes
    pushed by raw227..233 before the patched Eval entry. -/
structure FullImageRuntimeEvlisGuardPre (image : Image)
    (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop
    extends FullImageRuntimeCallPre image semantic machine limit reserve environment where
  dataBytes : DataBytesLoaded image machine
  guardReserve : 15908 ≤ reserve

/-- Full-image Evlis input replacing the legacy global-code/CS=07c0 entry. -/
structure FullImageRuntimeEvlisEntry (image : Image)
    (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (arguments environment : Ptr)
    extends FullImageRuntimeCallPre image semantic machine limit reserve
      environment : Prop where
  entry : machine.ip = 223
  argumentsWord : machine.regs .di = encodePtr arguments
  argumentsBound : PtrInHeap semantic.eval.data.next arguments

/-- The r36 application post plugs into the generalized full-image Evlis
    contract once the independently proved spare and child-room facts are
    supplied. -/
theorem fullImage_application_evlis_runtime_entry {image : Image}
    {input : RuntimeEvalState} {before evlisEntry : State}
    {limit parentReserve evlisReserve : Nat}
    {function arguments environment : Ptr}
    (parent : FullImageRuntimeCallPre image input before limit parentReserve
      environment)
    (rep : RuntimeSpareRep input evlisEntry limit)
    (room : RuntimeStackRoom input evlisEntry limit evlisReserve)
    (nativeCode : CodeBytesLoaded image evlisEntry)
    (patchedRuntime : PatchedRuntimeCodeLoaded image evlisEntry)
    (post : FullImageEvalApplicationEvlisPre image input.eval before
      evlisEntry function arguments environment) :
    FullImageRuntimeEvlisEntry image input evlisEntry limit evlisReserve
      arguments environment := by
  have common : FullImageRuntimeCallPre image input evlisEntry limit
      evlisReserve environment :=
    ⟨rep,post.runtime,nativeCode,patchedRuntime,post.codeSegment,
      (congrFun post.segments .ds).trans parent.dataSegment,post.stackSegment,
      (congrFun post.segments .es).trans parent.extraSegment,
      post.bx.trans parent.bx,
      (congrArg (fun flags => flags.direction) post.flags).trans
        parent.direction,
      room,post.environmentWord.trans parent.environmentWord,
      post.environmentBound⟩
  exact ⟨common,post.entry,post.argumentsWord,post.argumentsBound⟩

/-- Decoder/assembler bridge for either instruction in the first actual
    Evlis segment, using only the compiler-loaded local window. -/
theorem runtimeOriginalWindow_evlisDispatch_step {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 223 4)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (site : EvlisSite) (dispatch : site = .test ∨ site = .empty)
    (entry : machine.ip = BitVec.ofNat 16 (evlisSiteOffset site))
    (auxiliary : Bool) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute auxiliary (evlisSiteInstruction site)
        (evlisSiteLength site) machine) := by
  have siteWindow : RuntimeOriginalWindowLoaded image machine
      (evlisSiteOffset site) (evlisSiteLength site) := by
    rcases dispatch with rfl | rfl
    · simpa [evlisSiteOffset,evlisSiteLength] using
        loaded.subwindow (skip := 0) (kept := 2) (by omega)
    · simpa [evlisSiteOffset,evlisSiteLength] using
        loaded.subwindow (skip := 2) (kept := 2) (by omega)
  have consumed := fetch_runtimeOriginalWindow_prefix siteWindow cs entry
    (by cases site <;> simp [evlisSiteLength])
    (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := evlis_site_certificate site
    ((fetch machine).drop (evlisSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  refine ⟨auxiliary,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded]

/-- The first actual evaluator segment is TEST DI,DI; JZ249.  It executes
    from the generalized full-image entry without a global legacy code image
    and retains the real patched-runtime bytes. -/
theorem fullCompile_evlisDispatch_steps {text : String} {image : Image}
    {input : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {arguments environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeEvlisEntry image input machine limit reserve
      arguments environment)
    (auxiliary : Bool) :
    ArchitectureCore.Steps 2 machine (evlisDispatch auxiliary machine) ∧
    (evlisDispatch auxiliary machine).ip =
      (if (evlisTest auxiliary machine).flags.zero then
        BitVec.ofNat 16 249 else BitVec.ofNat 16 227) ∧
    RuntimePatchesLoaded image (evlisDispatch auxiliary machine) := by
  have window := fullCompile_evlisDispatch_originalWindow compiled
    pre.toFullImageRuntimeCallPre.runtime
  have first := runtimeOriginalWindow_evlisDispatch_step window
    pre.toFullImageRuntimeCallPre.codeSegment .test (Or.inl rfl)
    pre.entry auxiliary
  have testFrame := evlis_test_frame auxiliary machine
  have window1 : RuntimeOriginalWindowLoaded image
      (evlisTest auxiliary machine) 223 4 :=
    window.evlis_control_frame testFrame.memory
  have cs1 : (evlisTest auxiliary machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment :=
    (congrFun testFrame.segments .cs).trans
      pre.toFullImageRuntimeCallPre.codeSegment
  have second := runtimeOriginalWindow_evlisDispatch_step window1 cs1
    .empty (Or.inr rfl) (evlis_test_ip auxiliary pre.entry) false
  have dispatchFrame := evlis_dispatch_frame auxiliary machine
  exact ⟨.succ first (.succ second (.zero _)),
    evlis_dispatch_ip auxiliary pre.entry,
    pre.toFullImageRuntimeCallPre.runtime.evlis_control_frame
      dispatchFrame.memory⟩

/-- The nonempty Evlis setup is also outside every compiler patch interval. -/
theorem buildRuntime_evlisPrelude_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 227 ≤ index) (upper : index < 234) :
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

theorem fullCompile_evlisPrelude_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 227 7 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_evlisPrelude_value built
    (index := 227+i) (by omega) (by omega)
  have listSelected : runtime.toList[227+i]? =
      some (binaryByte (227+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (227+i),227+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (227+i) (BitVec.ofNat 8 (binaryByte (227+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem runtimeOriginalWindow_evlisPrelude_step_227 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 227 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 227) :
    ArchitectureCore.Step machine (evlisPrep1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 0) (kept := 2) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 2).map (fun i => binaryByte (227+i)) =
      [0xff,0x31] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.memory ⟨some .bx,some .di,0,.ds⟩),2) := by
    have decoded : SectorLisp.X86.decode
        ([0xff,0x31] ++ (fetch machine).drop 2) =
          some (.push (.memory ⟨some .bx,some .di,0,.ds⟩),2) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.push (.memory ⟨some .bx,some .di,0,.ds⟩))))),2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,2,decoded,.base false _ 2 machine⟩

theorem runtimeOriginalWindow_evlisPrelude_step_229 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 227 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 229) :
    ArchitectureCore.Step machine
      (execute (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩)) 2 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 2) (kept := 2) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 2).map (fun i => binaryByte (229+i)) =
      [0x8b,0x05] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩),2) := by
    have decoded : SectorLisp.X86.decode
        ([0x8b,0x05] ++ (fetch machine).drop 2) =
          some (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩),2) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))),2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,2,decoded,.base false _ 2 machine⟩

theorem runtimeOriginalWindow_evlisPrelude_step_231 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 227 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 231) :
    ArchitectureCore.Step machine
      (execute (.callRelative (BitVec.ofNat 16 175)) 3 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 4) (kept := 3) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 3).map (fun i => binaryByte (231+i)) =
      [0xe8,0xaf,0x00] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 175),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,0xaf,0x00] ++ (fetch machine).drop 3) =
          some (.callRelative (BitVec.ofNat 16 175),3) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.callRelative (BitVec.ofNat 16 175))))),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,3,decoded,.base false _ 3 machine⟩

/-- The real nonempty Evlis prelude saves the tail, loads its head through
    DS, and calls raw409.  The two SS writes are framed against all three
    compiler executable views; no legacy unpatched-runtime image is used. -/
theorem fullCompile_evlisPrelude_steps {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeCallPre image semantic machine limit reserve
      environment)
    (entry : machine.ip = BitVec.ofNat 16 227)
    (prefixReserve : 4 ≤ reserve) :
    ArchitectureCore.Steps 3 machine (evlisPrep3 machine) ∧
    (evlisPrep3 machine).ip = BitVec.ofNat 16 409 ∧
    CodeBytesLoaded image (evlisPrep3 machine) ∧
    RuntimePatchesLoaded image (evlisPrep3 machine) ∧
    PatchedRuntimeCodeLoaded image (evlisPrep3 machine) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have lower : 516 ≤ (machine.regs .sp).toNat := by
    have := pre.room.lower
    omega
  have upper : (machine.regs .sp).toNat+1 < 32768 := pre.room.upper
  have sp2Nat : (machine.regs .sp-2).toNat =
      (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 (by omega)
  let pushBefore := setReg (setIp machine (machine.ip+2)) .sp
    (machine.regs .sp-2)
  have runtimePushBefore : RuntimePatchesLoaded image pushBefore := by
    simpa [RuntimePatchesLoaded,pushBefore,setReg,setIp] using pre.runtime
  have runtimePushStore := runtimePushBefore.fullImage_stack_store compiled
    (st := pushBefore) (offset := machine.regs .sp-2)
    (value := readOperand machine
      (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using pre.stackSegment)
    (by rw [sp2Nat]; omega)
  have runtimePush : RuntimePatchesLoaded image (evlisPrep1 machine) := by
    simpa [evlisPrep1,SectorLisp.X86.execute,pushBefore] using runtimePushStore
  have runtimeMov : RuntimePatchesLoaded image (evlisPrep2 machine) := by
    simpa [RuntimePatchesLoaded,evlisPrep2,SectorLisp.X86.execute,
      writeOperand,setReg,setIp] using runtimePush
  have window0 := fullCompile_evlisPrelude_originalWindow compiled pre.runtime
  have first := runtimeOriginalWindow_evlisPrelude_step_227 window0
    pre.codeSegment entry
  have ip1 : (evlisPrep1 machine).ip = BitVec.ofNat 16 229 := by
    simp [evlisPrep1,SectorLisp.X86.execute,setReg,setIp,storeWord,
      setMemory,entry]
  have cs1 : (evlisPrep1 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [evlisPrep1,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory]
      using pre.codeSegment
  have window1 := fullCompile_evlisPrelude_originalWindow compiled runtimePush
  have secondRaw := runtimeOriginalWindow_evlisPrelude_step_229 window1 cs1 ip1
  have second : ArchitectureCore.Step (evlisPrep1 machine)
      (evlisPrep2 machine) := by
    simpa [evlisPrep2] using secondRaw
  have ip2 : (evlisPrep2 machine).ip = BitVec.ofNat 16 231 := by
    simp [evlisPrep2,evlisPrep1,SectorLisp.X86.execute,writeOperand,
      setReg,setIp,storeWord,setMemory,entry]
  have cs2 : (evlisPrep2 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [evlisPrep2,evlisPrep1,SectorLisp.X86.execute,writeOperand,
      setReg,setIp,storeWord,setMemory] using pre.codeSegment
  have window2 := fullCompile_evlisPrelude_originalWindow compiled runtimeMov
  have thirdRaw := runtimeOriginalWindow_evlisPrelude_step_231 window2 cs2 ip2
  have third : ArchitectureCore.Step (evlisPrep2 machine)
      (evlisPrep3 machine) := by
    simpa [evlisPrep3] using thirdRaw
  have frameExecutable : ∀ i : Nat, i < 65536 →
      (evlisPrep3 machine).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 i)) =
      machine.memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 i)) := by
    intro i iBound
    apply evlis_prep_byte_frame entry pre.stackSegment lower upper
    apply Or.inr
    have spBound : (machine.regs .sp).toNat < 65536 :=
      (machine.regs .sp).isLt
    rw [addresses.executionSegment,
      physical_ofNat_no_wrap (segment := 0x2000) (offset := i)
        (by decide) iBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 131072+i < 1048576)]
    omega
  have native : CodeBytesLoaded image (evlisPrep3 machine) := by
    intro i byte selected
    rw [frameExecutable (image.layout.codeStart+i)
      (codeOffset_lt addresses.codeBound selected)]
    exact pre.nativeCode i byte selected
  have runtime : RuntimePatchesLoaded image (evlisPrep3 machine) := by
    intro i byte member
    rw [frameExecutable i (addresses.runtimeOffsets i byte member)]
    exact pre.runtime i byte member
  have patched : PatchedRuntimeCodeLoaded image (evlisPrep3 machine) := by
    rcases pre.patchedRuntime with ⟨byte,members,bytes⟩
    refine ⟨byte,members,?_⟩
    intro i bound
    rw [frameExecutable i (by omega)]
    exact bytes i bound
  exact ⟨.succ first (.succ second (.succ third (.zero _))),
    by
      simp [evlisPrep3,evlisPrep2,evlisPrep1,SectorLisp.X86.execute,
        writeOperand,setReg,setIp,storeWord,setMemory,entry],
    native,runtime,patched⟩

/-- The recursive Eval call does not execute the historical raw409 TEST in a
    full image.  The compiler has replaced raw409..414 by a relative jump to
    native label 4, so this is the actual next machine state. -/
def fullImageEvlisEvalPatchAfter (image : Image) (machine : State) : State :=
  RuntimeCore.execute false
    (.jumpRelative
      (BitVec.ofNat 16 ((image.entry+13)+65536-412))) 3 machine

theorem fullCompile_evlisEvalPatch_step {text : String} {image : Image}
    {machine : State}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 409) :
    ArchitectureCore.Step machine
      (fullImageEvlisEvalPatchAfter image machine) := by
  exact patchedRuntime_evalPatch_step
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    runtime cs entry (fullCompile_label4 compiled)

theorem fullImageEvlisEvalPatchAfter_ip (image : Image) (machine : State)
    (entry : machine.ip = BitVec.ofNat 16 409) :
    (fullImageEvlisEvalPatchAfter image machine).ip =
      BitVec.ofNat 16 (image.entry+13) := by
  simp [fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp,entry,
    BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The actual patched Eval jump is control-only.  It preserves the complete
    generic full-image recursive-call contract while landing at the native
    label-4 entry; no legacy unpatched runtime premise is introduced. -/
theorem FullImageRuntimeCallPre.evalPatch_frame {image : Image}
    {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageRuntimeCallPre image semantic machine limit reserve
      environment) :
    FullImageRuntimeCallPre image semantic
      (fullImageEvlisEvalPatchAfter image machine) limit reserve environment := by
  let out := fullImageEvlisEvalPatchAfter image machine
  have memory : out.memory = machine.memory := by
    simp [out,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have segments : out.segments = machine.segments := by
    simp [out,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have registers : out.regs = machine.regs := by
    simp [out,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have flags : out.flags = machine.flags := by
    simp [out,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have evaluation : EvalMemoryRep semantic.eval out := by
    refine ⟨?_,?_,?_⟩
    · refine ⟨(congrFun segments .ds).trans
          pre.representation.runtime.evaluation.heap.ds,
        pre.representation.runtime.evaluation.heap.capacity,
        (congrFun registers .cx).trans
          pre.representation.runtime.evaluation.heap.frontier,
        pre.representation.runtime.evaluation.heap.domain,
        pre.representation.runtime.evaluation.heap.children,?_⟩
      intro address car cdr found
      simpa [MachineCell,loadWord,memory,segments] using
        pre.representation.runtime.evaluation.heap.encoded
          address car cdr found
    · apply atomic_fields_frame
        pre.representation.runtime.evaluation.atomic
        pre.representation.runtime.evaluation.heap.ds
        (congrFun segments .ds)
      · intro symbol car cdr found distance field
        rw [memory]
      · intro symbol car cdr found
        exact (pre.representation.runtime.evaluation.atomic
          symbol car cdr found).2.1
    · exact (congrFun registers .bp).trans
        pre.representation.runtime.evaluation.cache
  have representation : RuntimeSpareRep semantic out limit :=
    runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic out limit reserve := by
    rcases pre.room with ⟨lower,upper,spare,atomic⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [congrFun registers .sp] using lower
    · simpa only [congrFun registers .sp] using upper
    · simpa only [congrFun registers .sp] using spare
    · intro symbol car cdr found
      simpa only [congrFun registers .sp] using atomic symbol car cdr found
  have nativeCode : CodeBytesLoaded image out := by
    intro i byte selected
    simpa [memory,segments] using pre.nativeCode i byte selected
  have runtime : RuntimePatchesLoaded image out := by
    intro i byte selected
    simpa [memory,segments] using pre.runtime i byte selected
  have patchedRuntime : PatchedRuntimeCodeLoaded image out := by
    rcases pre.patchedRuntime with ⟨byte,members,bytes⟩
    refine ⟨byte,members,?_⟩
    intro i bound
    simpa [memory,segments] using bytes i bound
  exact ⟨representation,runtime,nativeCode,patchedRuntime,
    (congrFun segments .cs).trans pre.codeSegment,
    (congrFun segments .ds).trans pre.dataSegment,
    (congrFun segments .ss).trans pre.stackSegment,
    (congrFun segments .es).trans pre.extraSegment,
    (congrFun registers .bx).trans pre.bx,
    (congrArg (fun stateFlags => stateFlags.direction) flags).trans
      pre.direction,
    room,(congrFun registers .dx).trans pre.environmentWord,
    pre.environmentBound⟩

/-- The two actual Evlis stack stores are in the middle data-stack interval,
    so the compiler data bytes survive the raw227..233 prefix. -/
theorem FullImageRuntimeEvlisGuardPre.prelude_dataBytes {text : String}
    {image : Image} {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeEvlisGuardPre image semantic machine limit reserve
      environment)
    (entry : machine.ip = BitVec.ofNat 16 227) :
    DataBytesLoaded image (evlisPrep3 machine) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have lower : 516 ≤ (machine.regs .sp).toNat := by
    have roomLower := pre.toFullImageRuntimeCallPre.room.lower
    have reserveLower := pre.guardReserve
    omega
  have upper := pre.toFullImageRuntimeCallPre.room.upper
  intro i byte member
  have iBound := addresses.dataOffsets i byte member
  have range := fullCompile_dataStackRange compiled i byte member
  have dataSegmentWord : BitVec.ofNat 16 image.layout.segment =
      BitVec.ofNat 16 0x7c0 := by
    rw [addresses.dataSegment]
  have dataNat : (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 i)).toNat = 31744+i := by
    rw [dataSegmentWord,
      physical_ofNat_no_wrap (segment := 0x7c0) (offset := i)
        (by decide) iBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 31744+i < 1048576)]
  have frame := evlis_prep_byte_frame entry
    pre.toFullImageRuntimeCallPre.stackSegment lower upper
    (address := physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 i))
    (by
      rw [dataNat]
      rcases range with low | high
      · left
        have reserveLower := pre.guardReserve
        have roomLower := pre.toFullImageRuntimeCallPre.room.lower
        omega
      · right
        have roomUpper := pre.toFullImageRuntimeCallPre.room.upper
        omega)
  exact frame.trans (pre.dataBytes i byte member)

/-- Any full-image state retaining the compiled data view reconstructs the
    installed label-4 boundary word at DS:FFFC. -/
theorem fullImageEvlisGuard_boundary_word {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (dataBytes : DataBytesLoaded image machine)
    (ds : machine.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := dataBytes 65532 (BitVec.ofNat 8 0x20) members.1
  have high := dataBytes 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment,nextAddress,low,high]
  rfl

private theorem architectureSteps_append_evlis409 {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

/-- The honest full-image continuation of the raw227 Evlis head prefix:
    three historical instructions reach raw409, the patched jump reaches
    native label 4, and the complete three-instruction guard is executed.
    The result is deliberately exhaustive because the Evlis call contract
    currently supplies no value for the guard word at DS:fffc. -/
theorem fullCompile_evlisPrelude_evalGuard_steps {text : String}
    {image : Image} {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeCallPre image semantic machine limit reserve
      environment)
    (entry : machine.ip = BitVec.ofNat 16 227)
    (prefixReserve : 4 ≤ reserve) :
    let at409 := evlisPrep3 machine
    let landed := fullImageEvlisEvalPatchAfter image at409
    ArchitectureCore.Steps 7 machine (nativeLabel4GuardExit landed) ∧
      (((nativeLabel4AfterCmp landed).flags.carry = true ∧
          (nativeLabel4GuardExit landed).ip =
            BitVec.ofNat 16 (image.entry+11)) ∨
        ((nativeLabel4AfterCmp landed).flags.carry = false ∧
          (nativeLabel4GuardExit landed).ip =
            BitVec.ofNat 16 (image.entry+25))) := by
  dsimp only
  have prelude := fullCompile_evlisPrelude_steps compiled pre entry prefixReserve
  let at409 := evlisPrep3 machine
  let landed := fullImageEvlisEvalPatchAfter image at409
  have patchStep : ArchitectureCore.Step at409 landed :=
    fullCompile_evlisEvalPatch_step compiled prelude.2.2.2.1
      (by
        simpa [at409,evlisPrep3,evlisPrep2,evlisPrep1,
          SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
          using pre.codeSegment)
      prelude.2.1
  have landedIp : landed.ip = BitVec.ofNat 16 (image.entry+13) :=
    fullImageEvlisEvalPatchAfter_ip image at409 prelude.2.1
  have landedMemory : landed.memory = at409.memory := by
    simp [landed,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have landedSegments : landed.segments = at409.segments := by
    simp [landed,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have landedNative : CodeBytesLoaded image landed := by
    intro i byte selected
    simpa [landedMemory,landedSegments] using prelude.2.2.1 i byte selected
  have landedCs : landed.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [landedSegments]
    simpa [at409,evlisPrep3,evlisPrep2,evlisPrep1,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.codeSegment
  have cmpStep : ArchitectureCore.Step landed
      (nativeLabel4AfterCmp landed) := by
    exact nativeLabel4_cmp_step
      (fullCompile_nativeLabel4GuardLoaded compiled landedNative)
      landedCs landedIp
  have branchLoaded := fullCompile_nativeLabel4BranchLoaded compiled landedNative
  have branchStep : ArchitectureCore.Step (nativeLabel4AfterCmp landed)
      (nativeLabel4AfterBranch landed) := by
    exact nativeLabel4_branch_step branchLoaded.afterCmp
      (by simpa [nativeLabel4AfterCmp_segments] using landedCs)
      (nativeLabel4AfterCmp_ip landedIp)
  have trampolineLoaded :=
    fullCompile_nativeLabel4TrampolineLoaded compiled landedNative
  have guardSteps : ArchitectureCore.Steps 3 landed
      (nativeLabel4GuardExit landed) ∧
      (((nativeLabel4AfterCmp landed).flags.carry = true ∧
          (nativeLabel4GuardExit landed).ip =
            BitVec.ofNat 16 (image.entry+11)) ∨
        ((nativeLabel4AfterCmp landed).flags.carry = false ∧
          (nativeLabel4GuardExit landed).ip =
            BitVec.ofNat 16 (image.entry+25))) := by
    cases carry : (nativeLabel4AfterCmp landed).flags.carry
    · have branchIp := nativeLabel4AfterBranch_ip_of_not_carry landedIp carry
      have jumpStep := nativeLabel4_skip_step trampolineLoaded.afterBranch
        (by simpa [nativeLabel4AfterBranch_segments] using landedCs) branchIp
      refine ⟨?_,Or.inr ⟨rfl,?_⟩⟩
      · simpa [nativeLabel4GuardExit,carry] using
          (ArchitectureCore.Steps.succ cmpStep
            (.succ branchStep (.succ jumpStep (.zero _))))
      · simp [nativeLabel4GuardExit,carry,nativeLabel4SkipInstruction,
          RuntimeCore.execute,branchIp,setIp,BitVec.ofNat_add_ofNat,
          Nat.add_assoc]
    · have branchIp := nativeLabel4AfterBranch_ip_of_carry landedIp carry
      have jumpStep := nativeLabel4_error_step trampolineLoaded.afterBranch
        (by simpa [nativeLabel4AfterBranch_segments] using landedCs) branchIp
      refine ⟨?_,Or.inl ⟨rfl,?_⟩⟩
      · simpa [nativeLabel4GuardExit,carry] using
          (ArchitectureCore.Steps.succ cmpStep
            (.succ branchStep (.succ jumpStep (.zero _))))
      · simp only [nativeLabel4GuardExit,carry,↓reduceIte,
          nativeLabel4ErrorInstruction,RuntimeCore.execute,branchIp,setIp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega
  refine ⟨?_,guardSteps.2⟩
  have patchAndGuard : ArchitectureCore.Steps 4 at409
      (nativeLabel4GuardExit landed) :=
    .succ patchStep guardSteps.1
  simpa using architectureSteps_append_evlis409 prelude.1 patchAndGuard

/-- With the procedure-specific data view and four-byte-adjusted reserve, the
    recursive Evlis head call takes the successful native label-4 guard arm.
    The outcome is derived from the actual installed boundary word. -/
theorem fullCompile_evlisPrelude_evalGuard_normal_steps {text : String}
    {image : Image} {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeEvlisGuardPre image semantic machine limit reserve
      environment)
    (entry : machine.ip = BitVec.ofNat 16 227) :
    let at409 := evlisPrep3 machine
    let landed := fullImageEvlisEvalPatchAfter image at409
    ArchitectureCore.Steps 7 machine (nativeLabel4GuardExit landed) ∧
      (nativeLabel4GuardExit landed).ip =
        BitVec.ofNat 16 (image.entry+25) := by
  dsimp only
  let at409 := evlisPrep3 machine
  let landed := fullImageEvlisEvalPatchAfter image at409
  have traced := fullCompile_evlisPrelude_evalGuard_steps compiled
    pre.toFullImageRuntimeCallPre entry (by
      have := pre.guardReserve
      omega)
  have data409 : DataBytesLoaded image at409 := by
    simpa [at409] using pre.prelude_dataBytes compiled entry
  have dataLanded : DataBytesLoaded image landed := by
    simpa [DataBytesLoaded,landed,fullImageEvlisEvalPatchAfter,
      RuntimeCore.execute,setIp] using data409
  have dsLanded : landed.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    simpa [landed,at409,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,
      evlisPrep3,evlisPrep2,evlisPrep1,SectorLisp.X86.execute,writeOperand,
      setReg,setIp,storeWord,setMemory] using
        pre.toFullImageRuntimeCallPre.dataSegment
  have boundary := fullImageEvlisGuard_boundary_word compiled dataLanded dsLanded
  have parentLower := pre.toFullImageRuntimeCallPre.room.lower
  have reserveLower := pre.guardReserve
  have sp2Nat : (machine.regs .sp-2).toNat =
      (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 (by omega)
  have sp4Nat : (machine.regs .sp-2-2).toNat =
      (machine.regs .sp).toNat-4 := by
    calc
      (machine.regs .sp-2-2).toNat =
          (machine.regs .sp-2).toNat-2 :=
        word_decrement_toNat (machine.regs .sp-2) 2 (by
          rw [sp2Nat]
          omega)
      _ = (machine.regs .sp).toNat-4 := by
        rw [sp2Nat]
        omega
  have landedSp : landed.regs .sp = machine.regs .sp-2-2 := by
    have frame := (evlis_prep_frame machine).1
    simpa [landed,at409,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,
      setIp] using frame
  have stackFloor : 16416 ≤ (landed.regs .sp).toNat := by
    rw [landedSp,sp4Nat]
    omega
  have noCarry : (nativeLabel4AfterCmp landed).flags.carry = false := by
    change decide ((landed.regs .sp).toNat <
      (loadWord landed .ds (BitVec.ofNat 16 0xfffc)).toNat) = false
    rw [boundary]
    simp [show ¬ (landed.regs .sp).toNat < 16416 by omega]
  refine ⟨traced.1,?_⟩
  rcases traced.2 with taken | normal
  · cases taken.1.symm.trans noCarry
  · exact normal.2

/-- Continue the successful recursive Evlis head call through the first
    instruction of the actual native Eval body.  The instruction at
    `entry+25` is the compiler-emitted source-dependent near jump, so its
    destination is obtained from the assembled label table rather than from
    a semantic Eval-success premise. -/
theorem fullCompile_evlisPrelude_evalGuard_dispatchJump_steps {text : String}
    {image : Image} {semantic : RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageRuntimeEvlisGuardPre image semantic machine limit reserve
      environment)
    (entry : machine.ip = BitVec.ofNat 16 227) :
    let at409 := evlisPrep3 machine
    let landed := fullImageEvlisEvalPatchAfter image at409
    ∃ target,
      lookupLabel image.labels
          (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok target ∧
      let dispatched := RuntimeCore.execute false
        (nativeDispatchJumpInstruction image target) 3
        (nativeLabel4GuardExit landed)
      ArchitectureCore.Steps 8 machine dispatched ∧
        dispatched.ip = BitVec.ofNat 16 target := by
  dsimp only
  let at409 := evlisPrep3 machine
  let landed := fullImageEvlisEvalPatchAfter image at409
  have guarded := fullCompile_evlisPrelude_evalGuard_normal_steps compiled
    pre entry
  have prelude := fullCompile_evlisPrelude_steps compiled
    pre.toFullImageRuntimeCallPre entry (by
      have := pre.guardReserve
      omega)
  obtain ⟨target,found,jumpAt409⟩ :=
    fullCompile_nativeDispatchJumpLoaded compiled prelude.2.2.1
  have landedMemory : landed.memory = at409.memory := by
    simp [landed,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have jumpLanded : NativeDispatchJumpLoaded image landed target :=
    jumpAt409.memory_frame landedMemory
  have jumpGuard : NativeDispatchJumpLoaded image
      (nativeLabel4GuardExit landed) target :=
    jumpLanded.memory_frame (nativeLabel4GuardExit_memory landed)
  have landedSegments : landed.segments = at409.segments := by
    simp [landed,fullImageEvlisEvalPatchAfter,RuntimeCore.execute,setIp]
  have landedCs : landed.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [landedSegments]
    simpa [at409,evlisPrep3,evlisPrep2,evlisPrep1,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageRuntimeCallPre.codeSegment
  have guardCs : (nativeLabel4GuardExit landed).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact landedCs
  have jumpStep := nativeDispatchJump_step jumpGuard guardCs guarded.2
  obtain ⟨dispatchTarget,_dispatchFound,dispatchCode⟩ :=
    fullCompile_dispatchJump compiled
  have codeLength : 28 ≤ image.code.length := by
    have lengthEq := congrArg List.length dispatchCode
    simp [relativeBytes,wordBytes] at lengthEq
    omega
  have entryEq := (fullCompile_nativeEntry compiled).1
  have entryBound : image.entry+28 ≤ 65536 := by
    have codeBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have jumpIp := nativeDispatchJump_ip (target := target) entryBound guarded.2
  refine ⟨target,found,?_,jumpIp⟩
  simpa using architectureSteps_append_evlis409 guarded.1
    (.succ jumpStep (.zero _))

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_evlisDispatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_evlisDispatch_value
#print axioms SlispCompiler.Correctness.fullCompile_evlisDispatch_originalWindow
#print axioms SlispCompiler.Correctness.fullImage_application_evlis_runtime_entry
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evlisDispatch_step
#print axioms SlispCompiler.Correctness.fullCompile_evlisDispatch_steps
#print axioms SlispCompiler.Correctness.buildRuntime_evlisPrelude_value
#print axioms SlispCompiler.Correctness.fullCompile_evlisPrelude_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evlisPrelude_step_227
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evlisPrelude_step_229
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_evlisPrelude_step_231
#print axioms SlispCompiler.Correctness.fullCompile_evlisPrelude_steps
#print axioms SlispCompiler.Correctness.fullCompile_evlisEvalPatch_step
#print axioms SlispCompiler.Correctness.fullImageEvlisEvalPatchAfter_ip
#print axioms SlispCompiler.Correctness.FullImageRuntimeCallPre.evalPatch_frame
#print axioms SlispCompiler.Correctness.fullCompile_evlisPrelude_evalGuard_steps
#print axioms SlispCompiler.Correctness.fullCompile_evlisPrelude_evalGuard_normal_steps
#print axioms SlispCompiler.Correctness.fullCompile_evlisPrelude_evalGuard_dispatchJump_steps
