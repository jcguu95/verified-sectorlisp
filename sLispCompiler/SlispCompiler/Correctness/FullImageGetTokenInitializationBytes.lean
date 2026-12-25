import SlispCompiler.Correctness.FullImageGetTokenSourceGuardResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
/- Actual native MOV DI,CX emission at label9+12, not a legacy byte premise.
Aided by Muse Spark and Codex. -/
private theorem init_pushBytes_toList_cons (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem init_assembleBytesFrom_append_cons {labels : List (Nat × Nat)}
    (front back : List Asm) {offset finalOffset : Nat}
    {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels (front ++ back) offset output =
      .ok (finalOffset,finalOutput)) :
    ∃ middleOffset middleOutput,
      assembleBytesFrom labels front offset output =
        .ok (middleOffset,middleOutput) ∧
      assembleBytesFrom labels back middleOffset middleOutput =
        .ok (finalOffset,finalOutput) := by
  induction front generalizing offset output with
  | nil => exact ⟨offset,output,rfl,assembled⟩
  | cons item front ih =>
    cases encoded : encodeAsm labels offset item with
    | error failure => simp [assembleBytesFrom,encoded] at assembled
    | ok bytes =>
      by_cases invalid : bytes.any (fun byte => byte > 255)
      · simp [assembleBytesFrom,encoded,invalid] at assembled
      · have tail : assembleBytesFrom labels (front ++ back)
            (offset+item.size) (pushBytes output bytes) =
            .ok (finalOffset,finalOutput) := by
          simpa [assembleBytesFrom,encoded,invalid] using assembled
        obtain ⟨middleOffset,middleOutput,first,second⟩ := ih tail
        refine ⟨middleOffset,middleOutput,?_,second⟩
        simpa [assembleBytesFrom,encoded,invalid] using first

private theorem init_assembleBytesFrom_output_prefix_cons {labels : List (Nat × Nat)}
    {items : List Asm} {offset finalOffset : Nat}
    {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels items offset output =
      .ok (finalOffset,finalOutput)) :
    ∃ suffix, finalOutput.toList = output.toList ++ suffix := by
  induction items generalizing offset output with
  | nil =>
    simp [assembleBytesFrom] at assembled
    rcases assembled with ⟨rfl,rfl⟩
    exact ⟨[],by simp⟩
  | cons item items ih =>
    cases encoded : encodeAsm labels offset item with
    | error failure => simp [assembleBytesFrom,encoded] at assembled
    | ok bytes =>
      by_cases invalid : bytes.any (fun byte => byte > 255)
      · simp [assembleBytesFrom,encoded,invalid] at assembled
      · obtain ⟨suffix,equal⟩ :=
          ih (by simpa [assembleBytesFrom,encoded,invalid] using assembled)
        refine ⟨bytes.map (BitVec.ofNat 8) ++ suffix,?_⟩
        rw [equal,init_pushBytes_toList_cons]
        simp [List.append_assoc]

theorem assemble_unlabelled_literal_bytes {layout : Layout} {items before after : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    {literal : List Nat}
    (itemsEq : items = before ++ .bytes literal :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, target = layout.codeStart+(before.map Asm.size).sum ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take literal.length =
        literal.map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  refine ⟨target,rfl,by simp [target],?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [ite_eq_left collision] at assembled
    contradiction
  · rw [ite_eq_right collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .bytes literal :: after) (own ++ external) with
    | error failure =>
      rw [emitted] at assembled
      contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [ite_eq_left overflow] at assembled
        contradiction
      · rw [ite_eq_right overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := init_assembleBytesFrom_append_cons
          (labels := own ++ external)
          (front := before) (back := .bytes literal :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by
          rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes literal :: after) target beforeOutput =
              .ok (finalOffset,finalOutput) := by
          exact afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external) after
            (target+literal.length) (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases invalid : literal.any (fun byte => byte > 255) = true
        · rw [ite_eq_left invalid] at afterLabel
          contradiction
        · rw [ite_eq_right invalid] at afterLabel
          have afterLiteral : assembleBytesFrom (own ++ external) after
              (target+literal.length) (pushBytes beforeOutput literal) =
                .ok (finalOffset,finalOutput) := afterLabel
          obtain ⟨suffix,finalEq⟩ :=
            init_assembleBytesFrom_output_prefix_cons afterLiteral
          have literalOutput : (pushBytes beforeOutput literal).toList =
              beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
            init_pushBytes_toList_cons _ _
          have targetDiff : target-layout.codeStart =
              (before.map Asm.size).sum := by simp [target]
          rw [finalEq,literalOutput,targetDiff,← beforeLength]
          simp

/-- Native label9's real twelve-byte guard is followed by the emitted MOV
DI,CX literal. Its position is derived from actual assembly sizes. -/
theorem assemble_nativeGetToken_initialization_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 9 = .ok target ∧ layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart+12)).take 2 = [0x89,0xcf].map (BitVec.ofNat 8) ∧
      lookupLabel labels 20 = .ok (target+14) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenHead built
  have guardShape : items = before ++ .label 9 :: .bytes [0x3b,0x26,0xfc,0xff] ::
      .branch .below 3 :: ([movReg .di .cx,.label 20] ++ after) := by
    simpa [nativeGetTokenHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,_,found,_,base,position,_,_⟩ := assemble_label_literal_branch_prefix guardShape assembled
  let frontItems := before ++ [.label 9] ++ Full.stackGuard
  have moveShape : items = frontItems ++ .bytes [0x89,0xcf] :: (.label 20 :: after) := by
    simpa [frontItems,nativeGetTokenHead,Full.stackGuard,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site,sitePosition,_,window⟩ := assemble_unlabelled_literal_bytes moveShape assembled
  have siteEq : site = target+12 := by
    rw [sitePosition,position]
    simp [frontItems,Full.stackGuard,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have relative : site-layout.codeStart = target-layout.codeStart+12 := by rw [siteEq];omega
  let initializedItems := frontItems ++ [movReg .di .cx]
  have nextShape : items = initializedItems ++ .label 20 :: after := by
    simpa [initializedItems,frontItems,nativeGetTokenHead,List.append_assoc] using shape
  have nextFound := assemble_split_label_lookup nextShape assembled
  have nextPosition : layout.codeStart+(initializedItems.map Asm.size).sum = target+14 := by
    rw [position]
    simp [initializedItems,frontItems,Full.stackGuard,movReg,registerCode,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  exact ⟨target,found,base,by simpa [relative] using window,by simpa only [nextPosition] using nextFound⟩

def NativeGetTokenInitializationProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 9 = .ok target ∧ image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart+12)).take 2 = [0x89,0xcf].map (BitVec.ofNat 8) ∧
    lookupLabel image.labels 20 = .ok (target+14)

set_option maxHeartbeats 1000000 in
private theorem compileImage_initialization_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenInitializationProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenInitializationProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGetToken_initialization_bytes]

/-- Every successful full compile supplies the actual MOV bytes, uniformly
without running examples or assuming the runtime's original scanner layout. -/
theorem fullCompile_getToken_initialization_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenInitializationProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_initialization_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.assemble_unlabelled_literal_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_initialization_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_initialization_bytes
