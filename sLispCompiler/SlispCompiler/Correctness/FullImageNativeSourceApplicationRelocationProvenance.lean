import SlispCompiler.Correctness.FullImageNativeSourceBodyOccurrence
import SlispCompiler.Correctness.FullImageAssemblerEncodedWindow
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Real compiler application CALL/JMP relocation and return positions.
Aided by Muse Spark and Codex. -/
theorem assemble_nativeSourceCell_application_relocation_windows
    {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat} {head tail : Ptr}
    (nodeBound : node<source.initialHeap.size) (cell : source.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (built : Full.buildNativeAssembly source layout=.ok items) (assembled : assemble layout items external=.ok (bytes,labels))
    (evlisLabel : lookupLabel labels (Full.rawLabel 223)=.ok 223)
    (applyLabel : lookupLabel labels (Full.rawLabel 334)=.ok 334)
    (gcLabel : lookupLabel labels (Full.rawLabel 448)=.ok 448) :
    ∃ site,lookupLabel labels (1000+node)=.ok site ∧ layout.codeStart≤site ∧
      (bytes.drop (site+43-layout.codeStart)).take 3=([0xe8]++relativeBytes 223 (site+46)).map (BitVec.ofNat 8) ∧
      (bytes.drop (site+52-layout.codeStart)).take 3=([0xe8]++relativeBytes 334 (site+55)).map (BitVec.ofNat 8) ∧
      (bytes.drop (site+55-layout.codeStart)).take 3=([0xe9]++relativeBytes 448 (site+58)).map (BitVec.ofNat 8) := by
  obtain ⟨originalHead,originalTail,before,after,original,shape⟩ := buildNativeAssembly_sourceNode_complete nodeBound built
  have same := Option.some.inj (original.symm.trans cell)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst originalHead;subst originalTail
  have labelShape : items=before++.label (1000+node)::((nativeSourceCellHead head tail node).tail++nativeSourceCellBody head tail++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let site := layout.codeStart+(before.map Asm.size).sum
  let evlisBefore := before++nativeSourceCellHead head tail node++[pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail)]
  have evlisShape : items=evlisBefore++.call (Full.rawLabel 223)::([movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),.call (Full.rawLabel 334),.jump (Full.rawLabel 448),.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [evlisBefore,nativeSourceCellBody,notQuote,notCond,List.append_assoc]
  have evlisPosition : layout.codeStart+(evlisBefore.map Asm.size).sum=site+43 := by
    simp [evlisBefore,site,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  have evlisEncoded : encodeAsm labels (layout.codeStart+(evlisBefore.map Asm.size).sum) (.call (Full.rawLabel 223))=
      .ok ([0xe8]++relativeBytes 223 (site+46)) := by
    rw [evlisPosition];simp [encodeAsm,evlisLabel,Nat.add_assoc]
  have evlisWindow := assemble_encoded_occurrence_bytes evlisShape evlisEncoded assembled
  have evlisOffset : (evlisBefore.map Asm.size).sum=site+43-layout.codeStart := by omega
  rw [evlisOffset] at evlisWindow
  let applyBefore := before++nativeSourceCellHead head tail node++[pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail),.call (Full.rawLabel 223),movReg .si .ax,popReg .ax,movImm .ax (pointerWord head)]
  have applyShape : items=applyBefore++.call (Full.rawLabel 334)::([.jump (Full.rawLabel 448),.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [applyBefore,nativeSourceCellBody,notQuote,notCond,List.append_assoc]
  have applyPosition : layout.codeStart+(applyBefore.map Asm.size).sum=site+52 := by
    simp [applyBefore,site,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  have applyEncoded : encodeAsm labels (layout.codeStart+(applyBefore.map Asm.size).sum) (.call (Full.rawLabel 334))=
      .ok ([0xe8]++relativeBytes 334 (site+55)) := by
    rw [applyPosition];simp [encodeAsm,applyLabel,Nat.add_assoc]
  have applyWindow := assemble_encoded_occurrence_bytes applyShape applyEncoded assembled
  have applyOffset : (applyBefore.map Asm.size).sum=site+52-layout.codeStart := by omega
  rw [applyOffset] at applyWindow
  let gcBefore := before++nativeSourceCellHead head tail node++[pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail),.call (Full.rawLabel 223),movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),.call (Full.rawLabel 334)]
  have gcShape : items=gcBefore++.jump (Full.rawLabel 448)::([.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [gcBefore,nativeSourceCellBody,notQuote,notCond,List.append_assoc]
  have gcPosition : layout.codeStart+(gcBefore.map Asm.size).sum=site+55 := by
    simp [gcBefore,site,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  have gcEncoded : encodeAsm labels (layout.codeStart+(gcBefore.map Asm.size).sum) (.jump (Full.rawLabel 448))=
      .ok ([0xe9]++relativeBytes 448 (site+58)) := by
    rw [gcPosition];simp [encodeAsm,gcLabel,Nat.add_assoc]
  have gcWindow := assemble_encoded_occurrence_bytes gcShape gcEncoded assembled
  have gcOffset : (gcBefore.map Asm.size).sum=site+55-layout.codeStart := by omega
  rw [gcOffset] at gcWindow
  exact ⟨site,label,by dsimp [site];omega,by simpa [relativeBytes,wordBytes] using evlisWindow,
    by simpa [relativeBytes,wordBytes] using applyWindow,by simpa [relativeBytes,wordBytes] using gcWindow⟩

theorem assemble_raw_application_labels {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
      (fun offset => (Full.rawLabel offset,offset)))=.ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 223)=.ok 223 ∧ lookupLabel labels (Full.rawLabel 334)=.ok 334 ∧
      lookupLabel labels (Full.rawLabel 448)=.ok 448 := by
  exact ⟨assemble_external_lookup rfl assembled,assemble_external_lookup rfl assembled,assemble_external_lookup rfl assembled⟩

def NativeSourceApplicationRelocationProvenance (image : Image) : Prop :=
  ∀ node head tail,node<image.initialHeap.size → image.initialHeap.toList[node]?=some (head,tail) →
    (head == .atom 12)=false → (head == .atom 18)=false →
    ∃ site,lookupLabel image.labels (1000+node)=.ok site ∧ image.layout.codeStart≤site ∧
      (image.code.drop (site+43-image.layout.codeStart)).take 3=([0xe8]++relativeBytes 223 (site+46)).map (BitVec.ofNat 8) ∧
      (image.code.drop (site+52-image.layout.codeStart)).take 3=([0xe8]++relativeBytes 334 (site+55)).map (BitVec.ofNat 8) ∧
      (image.code.drop (site+55-image.layout.codeStart)).take 3=([0xe9]++relativeBytes 448 (site+58)).map (BitVec.ofNat 8)

theorem compileImage_nativeSourceApplicationRelocation_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceApplicationRelocationProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceApplicationRelocationProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_raw_application_labels,→ assemble_nativeSourceCell_application_relocation_windows]

theorem fullCompile_nativeSourceApplicationRelocation {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceApplicationRelocationProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceApplicationRelocation_satisfies source) compiled

end SlispCompiler.Correctness
