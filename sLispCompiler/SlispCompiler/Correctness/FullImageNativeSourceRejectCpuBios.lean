import SlispCompiler.Correctness.FullImageNativeSourceHeaderCurrentGuards
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
def nativeSourceRejectFinal (node reject label5 : Nat) (st : State) : State :=
  RuntimeCore.execute false (nativeSourceCellRejectTailJumpInstruction reject label5) 3 (nativeSourceMovePop node st)
/-- The actual compiler reject continuation MOV AX,node; POP SI; E9 label5
constructs CPU/BIOS3 to the genuine common evaluator label. Code/data/caller
memory are unchanged; SI is the real input stack word, never chosen history. -/
theorem fullCompile_native_source_reject_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {st : State} {node reject : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (10000+node)=.ok reject) (entry : st.ip=BitVec.ofNat 16 reject) :
    ∃ label5,lookupLabel image.labels 5=.ok label5 ∧
      RuntimeCore.Steps 3 st (nativeSourceRejectFinal node reject label5 st) ∧
      SectorLisp.X86.BiosExecution 3 st (nativeSourceRejectFinal node reject label5 st) world world [] ∧
      (nativeSourceRejectFinal node reject label5 st).ip=BitVec.ofNat 16 label5 ∧
      (nativeSourceRejectFinal node reject label5 st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
      (nativeSourceRejectFinal node reject label5 st).regs .sp=st.regs .sp+2 ∧
      (nativeSourceRejectFinal node reject label5 st).regs .si=loadWord st .ss (st.regs .sp) ∧
      CodeBytesLoaded image (nativeSourceRejectFinal node reject label5 st) ∧
      (nativeSourceRejectFinal node reject label5 st).memory=st.memory ∧
      (nativeSourceRejectFinal node reject label5 st).segments=st.segments ∧
      (∀ offset,loadWord (nativeSourceRejectFinal node reject label5 st) .ss offset=loadWord st .ss offset) := by
  obtain ⟨actual,label5,actualFound,labelFound,base,window⟩ := fullCompile_nativeSourceCellRejectTailCode compiled node nodeBound
  have same : actual=reject := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have tail : NativeSourceCellRejectTailLoaded image st reject node label5 :=
    nativeSourceCellRejectTailLoaded_of_code base window code
  have moveWindow : (image.code.drop (reject-image.layout.codeStart)).take 3=([0xb8]++wordBytes (32768+4*node)).map (BitVec.ofNat 8) := by
    have h := congrArg (fun bytes : List Byte => bytes.take 3) window
    simpa [List.take_take,wordBytes] using h
  have moveLoaded : NativeSourceLiteralLoaded image st reject ([0xb8]++wordBytes (32768+4*node)) :=
    NativeSourceLiteralLoaded.of_code base (by simpa [wordBytes] using moveWindow) code
  let moved := RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st
  have move := nativeSourcePointer_move_cpu moveLoaded cs entry
  have moveIP : moved.ip=BitVec.ofNat 16 (reject+3) := by
    change st.ip+3=BitVec.ofNat 16 (reject+3);rw [entry];exact BitVec.ofNat_add_ofNat reject 3
  have popFetch := fetch_nativeSourceCellRejectPop (machine:=moved) tail cs moveIP
  have popDecode := nativeSourceCell_rejectPop_decode ((fetch moved).drop 1)
  have complete : 0x5e::(fetch moved).drop 1=fetch moved := by
    rw [show 0x5e::(fetch moved).drop 1=[0x5e]++(fetch moved).drop 1 by rfl,←popFetch,List.take_append_drop]
  rw [complete] at popDecode
  have pop : RuntimeCore.Step moved (nativeSourceMovePop node st) := fullImageCons_base_cpu popDecode
  have popIP : (nativeSourceMovePop node st).ip=BitVec.ofNat 16 (reject+4) := by
    change moved.ip+1=BitVec.ofNat 16 (reject+4);rw [moveIP];exact BitVec.ofNat_add_ofNat (reject+3) 1
  have jumpFetch := fetch_nativeSourceCellRejectTailJump (machine:=nativeSourceMovePop node st) tail cs popIP
  have jumpDecode := nativeSourceCell_rejectTailJump_decode reject label5 ((fetch (nativeSourceMovePop node st)).drop 3)
  rw [←jumpFetch,List.take_append_drop] at jumpDecode
  have jump : RuntimeCore.Step (nativeSourceMovePop node st) (nativeSourceRejectFinal node reject label5 st) := fullImageCons_base_cpu jumpDecode
  have bound : reject+7≤65536 := by
    have h := congrArg List.length window
    simp [wordBytes,relativeBytes] at h
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have ip := nativeSourceCell_rejectTailJump_ip (label5:=label5) bound popIP
  have cpu : RuntimeCore.Steps 3 st (nativeSourceRejectFinal node reject label5 st) := .succ move (.succ pop (.succ jump (.zero _)))
  exact ⟨label5,labelFound,cpu,bios_execution_base_steps cpu world,ip,rfl,rfl,rfl,code,rfl,rfl,fun _ => rfl⟩
end SlispCompiler.Correctness
