import SlispCompiler.Correctness.FullImageNativeSourceHeaderSourceCpuBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual second original CDR CMP and its JNE/near-jump expansion occur at
source label+22. Source/compiler/assembler provenance supplies both labels. -/
theorem assemble_nativeSourceCell_cdr_compare_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target reject head tail,
      source.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel labels (1000+node)=.ok target ∧
      lookupLabel labels (10000+node)=.ok reject ∧ layout.codeStart≤target ∧
      (bytes.drop (target+22-layout.codeStart)).take 11=
        ([0x3d]++wordBytes (pointerWord tail)++[0x75,3,0xe9,3,0,0xe9]++relativeBytes reject (target+33)).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ := buildNativeAssembly_sourceNode_prefix nodeBound built
  have labelShape : items=before++.label (1000+node)::
      ([pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),.branch .notEqual (10000+node),
        load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual (10000+node),movImm .ax (32768+4*node),popReg .si]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let cmpBefore := before++[.label (1000+node),pushReg .si,movReg .si .ax,load .ax .si 0,cmpAx (pointerWord head),
    .branch .notEqual (10000+node),load .ax .si 2]
  have cmpShape : items=cmpBefore++.bytes ([0x3d]++wordBytes (pointerWord tail))::.branch .notEqual (10000+node)::
      ([movImm .ax (32768+4*node),popReg .si]++after) := by
    rw [labelShape];simp [cmpBefore,cmpAx,List.append_assoc]
  obtain ⟨cmpSite,reject,rejectFound,position,short,window⟩ := assemble_literal_branch_prefix cmpShape assembled
  have positionEq : cmpSite=target+22 := by
    rw [position]
    simp [cmpBefore,target,Asm.size,pushReg,movReg,load,cmpAx,wordBytes,registerCode,rmCode]
    omega
  have literalLength : ([0x3d]++wordBytes (pointerWord tail)).length=3 := by simp [wordBytes]
  rw [positionEq,literalLength] at window
  refine ⟨target,reject,head,tail,cell,label,rejectFound,by dsimp [target];omega,?_⟩
  simpa [branchOpcode,show target+22+3+8=target+33 by omega] using window

def NativeSourceCdrCompareWindowProvenance (image : Image) : Prop :=
  ∀ node,node<image.initialHeap.size → ∃ target reject head tail,
    image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (1000+node)=.ok target ∧
    lookupLabel image.labels (10000+node)=.ok reject ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+22-image.layout.codeStart)).take 11=
      ([0x3d]++wordBytes (pointerWord tail)++[0x75,3,0xe9,3,0,0xe9]++relativeBytes reject (target+33)).map (BitVec.ofNat 8)
/-- Real successful compiler construction preserves this second guard window. -/
theorem compileImage_nativeSourceCdrCompareWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceCdrCompareWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCdrCompareWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_cdr_compare_window]
theorem fullCompile_nativeSourceCdrCompareWindow {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceCdrCompareWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeSourceCdrCompareWindow_satisfies source) compiled
end SlispCompiler.Correctness
