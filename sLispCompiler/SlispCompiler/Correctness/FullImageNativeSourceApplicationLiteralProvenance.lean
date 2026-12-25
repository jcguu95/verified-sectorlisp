import SlispCompiler.Correctness.FullImageNativeSourceBodyOccurrence
import SlispCompiler.Correctness.FullImageAssemblerLiteralBlock
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Compiler application literals at+37 and+46 come from the real source
heap loop, with CALL positions accounted for. Aided by Muse Spark and Codex. -/
theorem assemble_nativeSourceCell_application_literal_windows {source : Image} {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat} {head tail : Ptr}
    (nodeBound : node<source.initialHeap.size) (cell : source.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (built : Full.buildNativeAssembly source layout=.ok items) (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels (1000+node)=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+37-layout.codeStart)).take 6=([0x52,0x51,0x50,0xbf]++wordBytes (pointerWord tail)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target+46-layout.codeStart)).take 6=([0x89,0xc6,0x58,0xb8]++wordBytes (pointerWord head)).map (BitVec.ofNat 8) := by
  obtain ⟨originalHead,otherTail,before,after,original,shape⟩ := buildNativeAssembly_sourceNode_complete nodeBound built
  have same := Option.some.inj (original.symm.trans cell)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst originalHead;subst otherTail
  have labelShape : items=before++.label (1000+node)::((nativeSourceCellHead head tail node).tail++nativeSourceCellBody head tail++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    simpa [nativeSourceCellHead,List.append_assoc] using shape
  have label := assemble_split_label_lookup labelShape assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  let literalBefore := before++nativeSourceCellHead head tail node
  let literals := [[0x52],[0x51],[0x50],[0xbf]++wordBytes (pointerWord tail)]
  have literalShape : items=literalBefore++literals.map Asm.bytes++
      ([.call (Full.rawLabel 223),movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),.call (Full.rawLabel 334),.jump (Full.rawLabel 448),
        .label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [literalBefore,literals,nativeSourceCellBody,notQuote,notCond,pushReg,movImm,registerCode,wordBytes,List.append_assoc]
  have window := assemble_literal_block_occurrence_bytes literalShape assembled
  have pos : (literalBefore.map Asm.size).sum=target+37-layout.codeStart := by
    simp [literalBefore,target,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  rw [pos] at window
  let middleBefore := literalBefore++[pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail),.call (Full.rawLabel 223)]
  let middleLiterals := [[0x89,0xc6],[0x58],[0xb8]++wordBytes (pointerWord head)]
  have middleShape : items=middleBefore++middleLiterals.map Asm.bytes++
      ([.call (Full.rawLabel 334),.jump (Full.rawLabel 448),.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after) := by
    rw [shape];simp [middleBefore,literalBefore,middleLiterals,nativeSourceCellBody,notQuote,notCond,movReg,popReg,movImm,registerCode,wordBytes,List.append_assoc]
  have middleWindow := assemble_literal_block_occurrence_bytes middleShape assembled
  have middlePos : (middleBefore.map Asm.size).sum=target+46-layout.codeStart := by
    simp [middleBefore,literalBefore,target,nativeSourceCellHead,Asm.size,pushReg,movReg,load,cmpAx,movImm,popReg,wordBytes,registerCode,rmCode];omega
  rw [middlePos] at middleWindow
  exact ⟨target,label,by dsimp [target];omega,by simpa [literals,wordBytes] using window,by simpa [middleLiterals,wordBytes] using middleWindow⟩
def NativeSourceApplicationLiteralProvenance (image : Image) : Prop :=
  ∀ node head tail,node<image.initialHeap.size → image.initialHeap.toList[node]?=some (head,tail) →
    (head == .atom 12)=false → (head == .atom 18)=false →
    ∃ target,lookupLabel image.labels (1000+node)=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target+37-image.layout.codeStart)).take 6=([0x52,0x51,0x50,0xbf]++wordBytes (pointerWord tail)).map (BitVec.ofNat 8) ∧
      (image.code.drop (target+46-image.layout.codeStart)).take 6=([0x89,0xc6,0x58,0xb8]++wordBytes (pointerWord head)).map (BitVec.ofNat 8)
theorem compileImage_nativeSourceApplicationLiteral_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeSourceApplicationLiteralProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceApplicationLiteralProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeSourceCell_application_literal_windows]
theorem fullCompile_nativeSourceApplicationLiteral {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeSourceApplicationLiteralProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeSourceApplicationLiteral_satisfies source) compiled
end SlispCompiler.Correctness
