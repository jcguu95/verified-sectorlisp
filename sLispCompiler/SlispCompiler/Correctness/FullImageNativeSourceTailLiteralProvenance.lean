import SlispCompiler.Correctness.FullImageAssemblerLiteralWindow
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual source header cdrLoad bytes are emitted at label+18. -/
theorem assemble_nativeSourceCell_cdrLoad_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target head tail,source.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+18-layout.codeStart)).take 4=([0x8b,0x84,2,0]).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ := buildNativeAssembly_sourceNode_prefix nodeBound built
  have labelShape : items=before++.label (1000+node)::([pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node),popReg .si]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++[.label (1000+node),pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node)]
  have literalShape : items=literalBefore++.bytes ([0x8b,0x84,2,0])::([cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node),popReg .si]++after) := by
    rw [labelShape];simp [literalBefore,pushReg,movReg,load,cmpAx,movImm,popReg,registerCode,rmCode,wordBytes,List.append_assoc]
  have window := assemble_literal_occurrence_bytes literalShape assembled
  have pos : (literalBefore.map Asm.size).sum=target+18-layout.codeStart := by
    simp [literalBefore,target,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode]
    omega
  rw [pos] at window
  exact ⟨target,head,tail,cell,label,by dsimp [target];omega,by simpa [wordBytes] using window⟩

/-- Actual source header movePointer bytes are emitted at label+33. -/
theorem assemble_nativeSourceCell_movePointer_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target head tail,source.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+33-layout.codeStart)).take 3=([0xb8]++wordBytes (32768+4*node)).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ := buildNativeAssembly_sourceNode_prefix nodeBound built
  have labelShape : items=before++.label (1000+node)::([pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node),popReg .si]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++[.label (1000+node),pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node)]
  have literalShape : items=literalBefore++.bytes ([0xb8]++wordBytes (32768+4*node))::([popReg .si]++after) := by
    rw [labelShape];simp [literalBefore,pushReg,movReg,load,cmpAx,movImm,popReg,registerCode,rmCode,wordBytes,List.append_assoc]
  have window := assemble_literal_occurrence_bytes literalShape assembled
  have pos : (literalBefore.map Asm.size).sum=target+33-layout.codeStart := by
    simp [literalBefore,target,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode]
    omega
  rw [pos] at window
  exact ⟨target,head,tail,cell,label,by dsimp [target];omega,by simpa [wordBytes] using window⟩

/-- Actual source header popSi bytes are emitted at label+36. -/
theorem assemble_nativeSourceCell_popSi_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target head tail,source.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+36-layout.codeStart)).take 1=([0x5e]).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ := buildNativeAssembly_sourceNode_prefix nodeBound built
  have labelShape : items=before++.label (1000+node)::([pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node),popReg .si]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++[.label (1000+node),pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node)]
  have literalShape : items=literalBefore++.bytes ([0x5e])::([]++after) := by
    rw [labelShape];simp [literalBefore,pushReg,movReg,load,cmpAx,movImm,popReg,registerCode,rmCode,wordBytes,List.append_assoc]
  have window := assemble_literal_occurrence_bytes literalShape assembled
  have pos : (literalBefore.map Asm.size).sum=target+36-layout.codeStart := by
    simp [literalBefore,target,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode]
    omega
  rw [pos] at window
  exact ⟨target,head,tail,cell,label,by dsimp [target];omega,by simpa [wordBytes] using window⟩

def NativeSourceCdrloadWindowProvenance (image : Image) : Prop :=
  ∀ node,node<image.initialHeap.size → ∃ target head tail,image.initialHeap.toList[node]?=some (head,tail) ∧
    lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+18-image.layout.codeStart)).take 4=([0x8b,0x84,2,0]).map (BitVec.ofNat 8)
theorem compileImage_nativeSourceCdrloadWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceCdrloadWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCdrloadWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_cdrLoad_window]
theorem fullCompile_nativeSourceCdrloadWindow {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceCdrloadWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceCdrloadWindow_satisfies source) compiled

def NativeSourceMovepointerWindowProvenance (image : Image) : Prop :=
  ∀ node,node<image.initialHeap.size → ∃ target head tail,image.initialHeap.toList[node]?=some (head,tail) ∧
    lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+33-image.layout.codeStart)).take 3=([0xb8]++wordBytes (32768+4*node)).map (BitVec.ofNat 8)
theorem compileImage_nativeSourceMovepointerWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceMovepointerWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceMovepointerWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_movePointer_window]
theorem fullCompile_nativeSourceMovepointerWindow {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceMovepointerWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceMovepointerWindow_satisfies source) compiled

def NativeSourcePopsiWindowProvenance (image : Image) : Prop :=
  ∀ node,node<image.initialHeap.size → ∃ target head tail,image.initialHeap.toList[node]?=some (head,tail) ∧
    lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+36-image.layout.codeStart)).take 1=([0x5e]).map (BitVec.ofNat 8)
theorem compileImage_nativeSourcePopsiWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourcePopsiWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourcePopsiWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_popSi_window]
theorem fullCompile_nativeSourcePopsiWindow {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourcePopsiWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourcePopsiWindow_satisfies source) compiled

end SlispCompiler.Correctness
