import SlispCompiler.Correctness.FullImageNativeSourceQuoteProvenance
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem NativeSourceLiteralLoaded.append_left {image : Image} {st : State} {site : Nat} {left right : List Nat}
    (loaded : NativeSourceLiteralLoaded image st site (left++right)) : NativeSourceLiteralLoaded image st site left := by
  intro i byte selected
  have inside : i<left.length := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  apply loaded i byte
  simpa [List.map_append,List.getElem?_append,inside] using selected
theorem NativeSourceLiteralLoaded.append_right {image : Image} {st : State} {site : Nat} {left right : List Nat}
    (loaded : NativeSourceLiteralLoaded image st site (left++right)) : NativeSourceLiteralLoaded image st (site+left.length) right := by
  intro i byte selected
  have h : ((left++right).map (BitVec.ofNat 8))[left.length+i]?=some byte := by
    simpa [List.map_append,List.getElem?_append,show ¬left.length+i<left.length by omega] using selected
  simpa [Nat.add_assoc] using loaded (left.length+i) byte h
theorem NativeSourceLiteralLoaded.same_memory {image : Image} {before final : State} {site : Nat} {literal : List Nat}
    (loaded : NativeSourceLiteralLoaded image before site literal) (memory : final.memory=before.memory) :
    NativeSourceLiteralLoaded image final site literal := by
  intro i byte selected;rw [memory];exact loaded i byte selected
def nativeSourceQuoteMoveInstruction (tail : Ptr) : RuntimeCore.Instruction := .moveWordImmediate .di (BitVec.ofNat 16 (pointerWord tail))
def nativeSourceQuoteLoadInstruction : RuntimeCore.Instruction := .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))
def nativeSourceQuoteMoved (tail : Ptr) (st : State) : State := RuntimeCore.execute false (nativeSourceQuoteMoveInstruction tail) 3 st
def nativeSourceQuoteLoaded (tail : Ptr) (st : State) : State := RuntimeCore.execute false nativeSourceQuoteLoadInstruction 4 (nativeSourceQuoteMoved tail st)
def nativeSourceQuoteFinal (tail : Ptr) (st : State) : State := RuntimeCore.execute false (.base (.base (.core .ret))) 1 (nativeSourceQuoteLoaded tail st)
theorem nativeSourceQuote_move_cpu {image : Image} {st : State} {site : Nat} {tail : Ptr}
    (loaded : NativeSourceLiteralLoaded image st site ([0xbf]++wordBytes (pointerWord tail)))
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (nativeSourceQuoteMoved tail st) := by
  have fetched : (fetch st).take 3=[0xbf]++wordBytes (pointerWord tail) := by
    unfold fetch;rw [←List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil];rw [cs,entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    rw [loaded 0 (BitVec.ofNat 8 0xbf) (by simp [wordBytes]),loaded 1 (BitVec.ofNat 8 ((pointerWord tail)%256)) (by simp [wordBytes]),loaded 2 (BitVec.ofNat 8 ((pointerWord tail)/256%256)) (by simp [wordBytes])]
    simp [wordBytes,BitVec.toNat_ofNat]
  have pointerBytes : BitVec.ofNat 16 ((pointerWord tail)%256+256*((pointerWord tail)/256%256))=BitVec.ofNat 16 (pointerWord tail) := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
  have logicNone : LogicCore.decode (0xbf::(pointerWord tail)%256::(pointerWord tail)/256%256::(fetch st).drop 3)=none := rfl
  have decoded : ArchitectureCore.decode (([0xbf]++wordBytes (pointerWord tail))++(fetch st).drop 3)=some (.base (nativeSourceQuoteMoveInstruction tail),3) := by
    simp [wordBytes,nativeSourceQuoteMoveInstruction,ArchitectureCore.decode,RuntimeCore.decode,logicNone,pointerBytes,regOfCode]
  rw [←fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded
theorem nativeSourceQuote_load_cpu {image : Image} {st : State} {site : Nat}
    (loaded : NativeSourceLiteralLoaded image st site [0x8b,0x85,0,0])
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (RuntimeCore.execute false nativeSourceQuoteLoadInstruction 4 st) := by
  have fetched : (fetch st).take 4=[0x8b,0x85,0,0] := by
    unfold fetch
    rw [←List.map_take,show (List.range 6).take 4=[0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2,address 3]
    rw [loaded 0 (BitVec.ofNat 8 0x8b) (by decide),loaded 1 (BitVec.ofNat 8 0x85) (by decide),loaded 2 (BitVec.ofNat 8 0) (by decide),loaded 3 (BitVec.ofNat 8 0) (by decide)]
    rfl
  have decoded : ArchitectureCore.decode ([0x8b,0x85,0,0]++(fetch st).drop 4)=some (.base nativeSourceQuoteLoadInstruction,4) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded
theorem nativeSourceQuote_ret_cpu {image : Image} {st : State} {site : Nat}
    (loaded : NativeSourceLiteralLoaded image st site [0xc3])
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (RuntimeCore.execute false (.base (.base (.core .ret))) 1 st) := by
  have fetched : (fetch st).take 1=[0xc3] := by
    unfold fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry,show (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 0=BitVec.ofNat 16 (site+0) by exact BitVec.ofNat_add_ofNat site 0]
    rw [loaded 0 (BitVec.ofNat 8 0xc3) (by decide)]
    rfl
  have decoded : ArchitectureCore.decode (0xc3::(fetch st).drop 1)=some (.base (.base (.base (.core .ret))),1) := rfl
  have full : 0xc3::(fetch st).drop 1=fetch st := by
    rw [show 0xc3::(fetch st).drop 1=[0xc3]++(fetch st).drop 1 by rfl,←fetched,List.take_append_drop]
  rw [full] at decoded
  exact fullImageCons_base_cpu decoded
/-- The compiler supplies all eight body bytes and constructs the real three
CPU/BIOS steps, reading current RAM and the actual caller word. -/
theorem fullCompile_native_source_quote_body_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {st : State} {node site : Nat} {tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (cell : image.initialHeap.toList[node]?=some (.atom 12,tail)) (code : CodeBytesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : st.ip=BitVec.ofNat 16 (site+37)) :
    RuntimeCore.Steps 3 st (nativeSourceQuoteFinal tail st) ∧ SectorLisp.X86.BiosExecution 3 st (nativeSourceQuoteFinal tail st) world world [] ∧
    (nativeSourceQuoteFinal tail st).ip=loadWord st .ss (st.regs .sp) ∧ (nativeSourceQuoteFinal tail st).regs .sp=st.regs .sp+2 ∧
    (nativeSourceQuoteFinal tail st).regs .ax=loadWord st .ds (BitVec.ofNat 16 (pointerWord tail)) ∧
    (nativeSourceQuoteFinal tail st).memory=st.memory ∧ (nativeSourceQuoteFinal tail st).segments=st.segments ∧
    CodeBytesLoaded image (nativeSourceQuoteFinal tail st) ∧ (∀ offset,loadWord (nativeSourceQuoteFinal tail st) .ss offset=loadWord st .ss offset) := by
  obtain ⟨actual,actualFound,base,window⟩ := fullCompile_nativeSourceQuoteBody compiled node tail nodeBound cell
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image st (site+37) (([0xbf]++wordBytes (pointerWord tail))++[0x8b,0x85,0,0,0xc3]) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes,List.append_assoc] using window) code
  have moved : NativeSourceLiteralLoaded image st (site+37) ([0xbf]++wordBytes (pointerWord tail)) := literal.append_left
  have rest : NativeSourceLiteralLoaded image st (site+40) ([0x8b,0x85,0,0]++[0xc3]) := by simpa [wordBytes] using literal.append_right
  have load : NativeSourceLiteralLoaded image (nativeSourceQuoteMoved tail st) (site+40) [0x8b,0x85,0,0] := rest.append_left.same_memory rfl
  have ret : NativeSourceLiteralLoaded image (nativeSourceQuoteLoaded tail st) (site+44) [0xc3] := by
    simpa [Nat.add_assoc] using rest.append_right.same_memory (show (nativeSourceQuoteLoaded tail st).memory=st.memory from rfl)
  have moveCpu := nativeSourceQuote_move_cpu moved cs entry
  have moveIP : (nativeSourceQuoteMoved tail st).ip=BitVec.ofNat 16 (site+40) := by
    change st.ip+3=BitVec.ofNat 16 (site+40);rw [entry];exact BitVec.ofNat_add_ofNat (site+37) 3
  have loadCpu := nativeSourceQuote_load_cpu load cs moveIP
  have loadIP : (nativeSourceQuoteLoaded tail st).ip=BitVec.ofNat 16 (site+44) := by
    change (nativeSourceQuoteMoved tail st).ip+4=BitVec.ofNat 16 (site+44);rw [moveIP];exact BitVec.ofNat_add_ofNat (site+40) 4
  have retCpu := nativeSourceQuote_ret_cpu ret cs loadIP
  have cpu : RuntimeCore.Steps 3 st (nativeSourceQuoteFinal tail st) := .succ moveCpu (.succ loadCpu (.succ retCpu (.zero _)))
  have value : (nativeSourceQuoteFinal tail st).regs .ax=loadWord st .ds (BitVec.ofNat 16 (pointerWord tail)) := by
    simp [nativeSourceQuoteFinal,nativeSourceQuoteLoaded,nativeSourceQuoteMoved,nativeSourceQuoteLoadInstruction,nativeSourceQuoteMoveInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,loadWord]
  exact ⟨cpu,bios_execution_base_steps cpu world,rfl,rfl,value,rfl,rfl,code,fun _ => rfl⟩
end SlispCompiler.Correctness
