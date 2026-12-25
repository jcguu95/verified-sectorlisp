import SlispCompiler.Correctness.FullImageRead20BufferGuardProvenance
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
/- Actual AA/96 and original label21 provenance, aided by Muse Spark and Codex. -/
private theorem read20store_pushBytes_toList_cons (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem read20store_assembleBytesFrom_append_cons {labels : List (Nat × Nat)}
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

private theorem read20store_assembleBytesFrom_output_prefix_cons {labels : List (Nat × Nat)}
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
        rw [equal,read20store_pushBytes_toList_cons]
        simp [List.append_assoc]

private theorem read20store_unlabelled_literal_bytes {layout : Layout} {items before after : List Asm}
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
        have beforeSplit := read20store_assembleBytesFrom_append_cons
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
            read20store_assembleBytesFrom_output_prefix_cons afterLiteral
          have literalOutput : (pushBytes beforeOutput literal).toList =
              beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
            read20store_pushBytes_toList_cons _ _
          have targetDiff : target-layout.codeStart =
              (before.map Asm.size).sum := by simp [target]
          rw [finalEq,literalOutput,targetDiff,← beforeLength]
          simp

theorem assemble_nativeRead20_store_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels 20=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart+24)).take 2=[0xaa,0x96].map (BitVec.ofNat 8) ∧
      lookupLabel labels 21=.ok (target+26) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_read20BufferGuardBlock built
  let target := layout.codeStart+(before.map Asm.size).sum
  have labelShape : items=before ++ .label 20 ::
      .bytes [0x88,0xd0,0x3c,0x20] :: .branch .belowOrEqual 21 :: .bytes [0x3b,0x3e,0xfe,0xff] ::
      .branch .above 2 :: .bytes [0xaa,0x96] :: .label 21 :: after := by
    simpa [nativeRead20BufferGuardBlock,List.append_assoc] using shape
  have found : lookupLabel labels 20=.ok target := assemble_split_label_lookup labelShape assembled
  let front := before ++ [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2]
  have storeShape : items=front ++ .bytes [0xaa,0x96] :: .label 21 :: after := by
    simpa [front,List.append_assoc] using labelShape
  obtain ⟨site,position,_,window⟩ := read20store_unlabelled_literal_bytes storeShape assembled
  have siteEq : site=target+24 := by rw [position];simp [front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have base : layout.codeStart≤target := by simp [target]
  have relative : site-layout.codeStart=target-layout.codeStart+24 := by rw [siteEq];omega
  let stored := front ++ [.bytes [0xaa,0x96]]
  have nextShape : items=stored ++ .label 21 :: after := by simpa [stored,List.append_assoc] using storeShape
  have nextFound := assemble_split_label_lookup nextShape assembled
  have nextPosition : layout.codeStart+(stored.map Asm.size).sum=target+26 := by
    simp [stored,front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  exact ⟨target,found,base,by simpa [relative] using window,by simpa only [nextPosition] using nextFound⟩
def NativeRead20StoreProvenance (image : Image) : Prop :=
  ∃ target,lookupLabel image.labels 20=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target-image.layout.codeStart+24)).take 2=[0xaa,0x96].map (BitVec.ofNat 8) ∧
    lookupLabel image.labels 21=.ok (target+26)
set_option maxHeartbeats 1000000 in
private theorem compileImage_read20_store_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeRead20StoreProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead20StoreProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeRead20_store_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled
theorem fullCompile_read20_store_bytes {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeRead20StoreProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_read20_store_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.assemble_nativeRead20_store_bytes
#print axioms SlispCompiler.Correctness.fullCompile_read20_store_bytes
