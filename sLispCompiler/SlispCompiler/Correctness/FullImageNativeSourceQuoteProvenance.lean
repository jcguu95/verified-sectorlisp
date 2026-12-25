import SlispCompiler.Correctness.FullImageNativeSourceBodyOccurrence
import SlispCompiler.Correctness.FullImageAssemblerLiteralBlock
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Compiler QUOTE specialization emits its actual eight-byte body at+37,
including RET. The source pair comes from the real compiler heap loop. -/
theorem assemble_nativeSourceCell_quote_body_window {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat} {tail : Ptr}
    (nodeBound : node<source.initialHeap.size) (cell : source.initialHeap.toList[node]?=some (.atom 12,tail))
    (built : Full.buildNativeAssembly source layout=.ok items) (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+37-layout.codeStart)).take 8=([0xbf]++wordBytes (pointerWord tail)++[0x8b,0x85,0,0,0xc3]).map (BitVec.ofNat 8) := by
  obtain ⟨head,otherTail,before,after,original,shape⟩ := buildNativeAssembly_sourceNode_complete nodeBound built
  have same := Option.some.inj (original.symm.trans cell)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst head;subst otherTail
  have labelShape : items=before++.label (1000+node)::((nativeSourceCellHead (.atom 12) tail node).tail++nativeSourceCellBody (.atom 12) tail++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++nativeSourceCellHead (.atom 12) tail node
  let literals := [[0xbf]++wordBytes (pointerWord tail),[0x8b,0x85,0,0],[0xc3]]
  have literalShape : items=literalBefore++literals.map Asm.bytes++([.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [literalBefore,literals,nativeSourceCellBody,movImm,load,registerCode,rmCode,wordBytes,List.append_assoc]
  have window := assemble_literal_block_occurrence_bytes literalShape assembled
  have pos : (literalBefore.map Asm.size).sum=target+37-layout.codeStart := by
    simp [literalBefore,target,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  rw [pos] at window
  exact ⟨target,label,by dsimp [target];omega,by simpa [literals,wordBytes] using window⟩
def NativeSourceQuoteBodyProvenance (image : Image) : Prop :=
  ∀ node tail,node<image.initialHeap.size → image.initialHeap.toList[node]?=some (.atom 12,tail) →
    ∃ target,lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target+37-image.layout.codeStart)).take 8=([0xbf]++wordBytes (pointerWord tail)++[0x8b,0x85,0,0,0xc3]).map (BitVec.ofNat 8)
theorem compileImage_nativeSourceQuoteBody_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceQuoteBodyProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceQuoteBodyProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_quote_body_window]
theorem fullCompile_nativeSourceQuoteBody {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceQuoteBodyProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceQuoteBody_satisfies source) compiled
end SlispCompiler.Correctness
