import SlispCompiler.Correctness.FullImageNativeSourceTailLiteralProvenance
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual literal bytes loaded at their size-accounted native code address. -/
def NativeSourceLiteralLoaded (image : Image) (st : State) (site : Nat) (literal : List Nat) : Prop :=
  ∀ i byte,(literal.map (BitVec.ofNat 8))[i]?=some byte →
    st.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (site+i)))=byte
theorem NativeSourceLiteralLoaded.of_code {image : Image} {st : State} {site : Nat} {literal : List Nat}
    (base : image.layout.codeStart≤site)
    (window : (image.code.drop (site-image.layout.codeStart)).take literal.length=literal.map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image st) : NativeSourceLiteralLoaded image st site literal := by
  intro i byte selected
  have inside : i<literal.length := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have h := congrArg (fun bytes : List Byte => bytes[i]?) window
  simp only [List.getElem?_take,inside,if_pos,List.getElem?_drop,selected] at h
  have loaded := code (site-image.layout.codeStart+i) byte h
  simpa [show image.layout.codeStart+(site-image.layout.codeStart+i)=site+i by omega] using loaded
/-- Compiler-derived load, source-pointer move and SI restore, including the
full37-byte header address bound. No input byte-window premise. -/
theorem fullCompile_native_source_tail_literals_loaded {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site) :
    ∃ head tail,image.initialHeap.toList[node]?=some (head,tail) ∧ site+37≤65536 ∧
      NativeSourceLiteralLoaded image st (site+18) [0x8b,0x84,2,0] ∧
      NativeSourceLiteralLoaded image st (site+33) ([0xb8]++wordBytes (32768+4*node)) ∧
      NativeSourceLiteralLoaded image st (site+36) [0x5e] := by
  obtain ⟨loadSite,head,tail,cell,loadFound,loadBase,loadCode⟩ := fullCompile_nativeSourceCdrloadWindow compiled node nodeBound
  obtain ⟨moveSite,mh,mt,mc,moveFound,moveBase,moveCode⟩ := fullCompile_nativeSourceMovepointerWindow compiled node nodeBound
  obtain ⟨popSite,ph,pt,pc,popFound,popBase,popCode⟩ := fullCompile_nativeSourcePopsiWindow compiled node nodeBound
  have loadEq : loadSite=site := by rw [found] at loadFound;exact (Except.ok.inj loadFound).symm
  have moveEq : moveSite=site := by rw [found] at moveFound;exact (Except.ok.inj moveFound).symm
  have popEq : popSite=site := by rw [found] at popFound;exact (Except.ok.inj popFound).symm
  subst loadSite;subst moveSite;subst popSite
  have bound : site+37≤65536 := by
    have length := congrArg List.length popCode
    simp at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  exact ⟨head,tail,cell,bound,NativeSourceLiteralLoaded.of_code (by omega) loadCode code,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes] using moveCode) code,
    NativeSourceLiteralLoaded.of_code (by omega) popCode code⟩
def nativeSourceCdrLoadInstruction : RuntimeCore.Instruction := .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .si,none,2,.ds⟩))))
/-- Actual four-byte CDR LOAD decode and CPU execution. -/
theorem nativeSourceCdr_load_cpu {image : Image} {st : State} {site : Nat}
    (loaded : NativeSourceLiteralLoaded image st site [0x8b,0x84,2,0])
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st) := by
  have fetched : (fetch st).take 4=[0x8b,0x84,2,0] := by
    unfold fetch
    rw [←List.map_take,show (List.range 6).take 4=[0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2,address 3]
    rw [loaded 0 (BitVec.ofNat 8 0x8b) (by decide),loaded 1 (BitVec.ofNat 8 0x84) (by decide),loaded 2 (BitVec.ofNat 8 2) (by decide),loaded 3 (BitVec.ofNat 8 0) (by decide)]
    rfl
  have decoded : ArchitectureCore.decode ([0x8b,0x84,2,0]++(fetch st).drop 4)=some (.base nativeSourceCdrLoadInstruction,4) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded
/-- Actual source pointer MOV reuses its existing base decoder certificate. -/
theorem nativeSourcePointer_move_cpu {image : Image} {st : State} {site node : Nat}
    (loaded : NativeSourceLiteralLoaded image st site ([0xb8]++wordBytes (32768+4*node)))
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st) := by
  have block : NativeSourceCellRejectTargetLoaded image st site node := loaded
  have fetched := fetch_nativeSourceCellRejectTarget block cs entry
  have decoded := nativeSourceCell_rejectTarget_decode node ((fetch st).drop 3)
  rw [←fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded
/-- Actual POP SI fetch and base decode restore the real saved stack word. -/
theorem nativeSourceSi_pop_cpu {image : Image} {st : State} {site : Nat}
    (loaded : NativeSourceLiteralLoaded image st site [0x5e])
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1 st) := by
  have fetched : (fetch st).take 1=[0x5e] := by
    unfold fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry,show (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 0=BitVec.ofNat 16 (site+0) by exact BitVec.ofNat_add_ofNat site 0]
    rw [loaded 0 (BitVec.ofNat 8 0x5e) (by decide)]
    rfl
  have decoded := nativeSourceCell_rejectPop_decode ((fetch st).drop 1)
  have full : 0x5e::(fetch st).drop 1=fetch st := by
    rw [show 0x5e::(fetch st).drop 1=[0x5e]++(fetch st).drop 1 by rfl,←fetched,List.take_append_drop]
  rw [full] at decoded
  exact fullImageCons_base_cpu decoded
end SlispCompiler.Correctness
