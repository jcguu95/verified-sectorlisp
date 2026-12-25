import SlispCompiler.Correctness.FullImageNativeSourceBodyOccurrence
import SlispCompiler.Correctness.FullImageAssemblerLiteralBlock
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual compiler COND specialization emits MOV DI and a relocated
near jump at source+37. Aided by Muse Spark and Codex. -/
theorem assemble_nativeSourceCell_cond_body_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat} {tail : Ptr}
    (nodeBound : node<source.initialHeap.size) (cell : source.initialHeap.toList[node]?=some (.atom 18,tail))
    (built : Full.buildNativeAssembly source layout=.ok items) (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target destination,lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      lookupLabel labels (Full.rawLabel 390)=.ok destination ∧
      (bytes.drop (target+37-layout.codeStart)).take 6=
        ([0xbf]++wordBytes (pointerWord tail)++[0xe9]++relativeBytes destination (target+43)).map (BitVec.ofNat 8) := by
  obtain ⟨head,otherTail,before,after,original,shape⟩ := buildNativeAssembly_sourceNode_complete nodeBound built
  have same := Option.some.inj (original.symm.trans cell)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst head;subst otherTail
  have labelShape : items=before++.label (1000+node)::((nativeSourceCellHead (.atom 18) tail node).tail++nativeSourceCellBody (.atom 18) tail++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++nativeSourceCellHead (.atom 18) tail node
  have literalShape : items=literalBefore++.bytes ([0xbf]++wordBytes (pointerWord tail))::
      .jump (Full.rawLabel 390)::([.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [literalBefore,nativeSourceCellBody,movImm,registerCode,List.append_assoc]
  obtain ⟨body,destination,jumpLabel,bodyPosition,window⟩ := assemble_literal_jump_prefix literalShape assembled
  have pos : body=target+37 := by
    rw [bodyPosition]
    simp [literalBefore,target,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode,Nat.add_assoc]
  rw [pos] at window
  exact ⟨target,destination,label,by dsimp [target];omega,jumpLabel,by simpa [wordBytes,Nat.add_assoc] using window⟩

def NativeSourceCondBodyProvenance (image : Image) : Prop :=
  ∀ node tail,node<image.initialHeap.size → image.initialHeap.toList[node]?=some (.atom 18,tail) →
    ∃ target destination,lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
      lookupLabel image.labels (Full.rawLabel 390)=.ok destination ∧
      (image.code.drop (target+37-image.layout.codeStart)).take 6=
        ([0xbf]++wordBytes (pointerWord tail)++[0xe9]++relativeBytes destination (target+43)).map (BitVec.ofNat 8)
theorem compileImage_nativeSourceCondBody_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceCondBodyProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCondBodyProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_cond_body_window]
theorem fullCompile_nativeSourceCondBody {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceCondBodyProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceCondBody_satisfies source) compiled

/-- The compiler's external relocation table fixes the COND target to Evcon. -/
theorem assemble_raw_cond_label {layout : Layout} {items : List Asm} {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset)))=.ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 390)=.ok 390 := by
  apply assemble_external_lookup (assembled := assembled)
  rfl
theorem compileImage_raw_cond_label (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image => lookupLabel image.labels (Full.rawLabel 390)=.ok 390) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_raw_cond_label]
theorem fullCompile_raw_cond_label {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    lookupLabel image.labels (Full.rawLabel 390)=.ok 390 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (output := image) (compileImage_raw_cond_label source) compiled
end SlispCompiler.Correctness
