import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native Read9Init procedure. -/
def nativeRead9InitHead : List Asm :=
  [.label 9] ++ Full.stackGuard ++ [movReg .di .cx,.label 20,.bytes [0x88,0xd0,0x3c,0x20]]

private def nativeBeforeRead9InitHead : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174)]

private theorem resultMap_read9InitHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeRead9InitHead ++ nativeRead9InitHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeRead9InitHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeRead9InitHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_read9InitHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeRead9InitHead ++ nativeRead9InitHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeRead9InitHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_read9InitHead built

private theorem buildNativeAssemblyBody_read9InitHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead9InitHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_read9InitHead
  simpa [nativeBeforeRead9InitHead,nativeRead9InitHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

private theorem buildNativeAssembly_read9InitHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead9InitHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_read9InitHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

private theorem read9init_pushBytes_toList_cons (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem read9init_assembleBytesFrom_append_cons {labels : List (Nat × Nat)}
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

private theorem read9init_assembleBytesFrom_output_prefix_cons {labels : List (Nat × Nat)}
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
        rw [equal,read9init_pushBytes_toList_cons]
        simp [List.append_assoc]

private theorem read9init_unlabelled_literal_bytes {layout : Layout} {items before after : List Asm}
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
        have beforeSplit := read9init_assembleBytesFrom_append_cons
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
            read9init_assembleBytesFrom_output_prefix_cons afterLiteral
          have literalOutput : (pushBytes beforeOutput literal).toList =
              beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
            read9init_pushBytes_toList_cons _ _
          have targetDiff : target-layout.codeStart =
              (before.map Asm.size).sum := by simp [target]
          rw [finalEq,literalOutput,targetDiff,← beforeLength]
          simp

private theorem assemble_read9_initialization_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels 9=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart+12)).take 2=[0x89,0xcf].map (BitVec.ofNat 8) ∧
      lookupLabel labels 20=.ok (target+14) ∧
      (bytes.drop (target-layout.codeStart+14)).take 4=[0x88,0xd0,0x3c,0x20].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_read9InitHead built
  have guardShape : items=before ++ .label 9 :: .bytes [0x3b,0x26,0xfc,0xff] ::
      .branch .below 3 :: ([movReg .di .cx,.label 20,.bytes [0x88,0xd0,0x3c,0x20]] ++ after) := by
    simpa [nativeRead9InitHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,_,found,_,base,position,_,_⟩ := assemble_label_literal_branch_prefix guardShape assembled
  let frontItems := before ++ [.label 9] ++ Full.stackGuard
  have moveShape : items=frontItems ++ .bytes [0x89,0xcf] :: (.label 20 :: .bytes [0x88,0xd0,0x3c,0x20] :: after) := by
    simpa [frontItems,nativeRead9InitHead,Full.stackGuard,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site,sitePosition,_,window⟩ := read9init_unlabelled_literal_bytes moveShape assembled
  have siteEq : site=target+12 := by
    rw [sitePosition,position]
    simp [frontItems,Full.stackGuard,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have relative : site-layout.codeStart=target-layout.codeStart+12 := by rw [siteEq];omega
  let initializedItems := frontItems ++ [movReg .di .cx]
  have nextShape : items=initializedItems ++ .label 20 :: .bytes [0x88,0xd0,0x3c,0x20] :: after := by
    simpa [initializedItems,frontItems,nativeRead9InitHead,List.append_assoc] using shape
  have nextFound := assemble_split_label_lookup nextShape assembled
  have nextPosition : layout.codeStart+(initializedItems.map Asm.size).sum=target+14 := by
    rw [position]
    simp [initializedItems,frontItems,Full.stackGuard,movReg,registerCode,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  let nextItems := initializedItems ++ [.label 20]
  have loadShape : items=nextItems ++ .bytes [0x88,0xd0,0x3c,0x20] :: after := by
    simpa [nextItems,List.append_assoc] using nextShape
  obtain ⟨loadSite,loadPosition,_,loadWindow⟩ := read9init_unlabelled_literal_bytes loadShape assembled
  have loadEq : loadSite=target+14 := by
    rw [loadPosition];simpa [nextItems,Asm.size,List.map_append,List.sum_append] using nextPosition
  have loadRelative : loadSite-layout.codeStart=target-layout.codeStart+14 := by rw [loadEq];omega
  exact ⟨target,found,base,by simpa [relative] using window,by simpa only [nextPosition] using nextFound,
    by simpa [loadRelative] using loadWindow⟩

def NativeRead9InitializationProvenance (image : Image) : Prop :=
  ∃ target,lookupLabel image.labels 9=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target-image.layout.codeStart+12)).take 2=[0x89,0xcf].map (BitVec.ofNat 8) ∧
    lookupLabel image.labels 20=.ok (target+14) ∧
    (image.code.drop (target-image.layout.codeStart+14)).take 4=[0x88,0xd0,0x3c,0x20].map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
private theorem compileImage_read9_initialization_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeRead9InitializationProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead9InitializationProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_read9_initialization_bytes]

theorem fullCompile_read9_initialization_bytes {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeRead9InitializationProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_read9_initialization_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read9_initialization_bytes
