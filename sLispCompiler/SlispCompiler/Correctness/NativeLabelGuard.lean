import SlispCompiler.Correctness.FullNativeEntry
import SlispCompiler.Correctness.NativeLabelProvenance
import SlispCompiler.Correctness.AssemblerBounds

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384

private theorem pushBytes_toList (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem assembleBytesFrom_output_prefix {labels : List (Nat × Nat)}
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
      · have tail := ih (by simpa [assembleBytesFrom,encoded,invalid] using assembled)
        obtain ⟨suffix,equal⟩ := tail
        refine ⟨bytes.map (BitVec.ofNat 8) ++ suffix,?_⟩
        rw [equal,pushBytes_toList]
        simp [List.append_assoc]

private theorem assembleBytesFrom_append {labels : List (Nat × Nat)}
    (front suffix : List Asm) {offset finalOffset : Nat}
    {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels (front ++ suffix) offset output =
      .ok (finalOffset,finalOutput)) :
    ∃ middleOffset middleOutput,
      assembleBytesFrom labels front offset output =
          .ok (middleOffset,middleOutput) ∧
      assembleBytesFrom labels suffix middleOffset middleOutput =
          .ok (finalOffset,finalOutput) := by
  induction front generalizing offset output with
  | nil => exact ⟨offset,output,rfl,assembled⟩
  | cons item front ih =>
    cases encoded : encodeAsm labels offset item with
    | error failure => simp [assembleBytesFrom,encoded] at assembled
    | ok bytes =>
      by_cases invalid : bytes.any (fun byte => byte > 255)
      · simp [assembleBytesFrom,encoded,invalid] at assembled
      · have tail : assembleBytesFrom labels (front ++ suffix)
            (offset+item.size) (pushBytes output bytes) =
            .ok (finalOffset,finalOutput) := by
          simpa [assembleBytesFrom,encoded,invalid] using assembled
        obtain ⟨middleOffset,middleOutput,first,second⟩ :=
          ih tail
        refine ⟨middleOffset,middleOutput,?_,second⟩
        simpa [assembleBytesFrom,encoded,invalid] using first

private theorem nativeEntryAssembly_size (source : Image) :
    (Full.nativeEntryAssembly source |>.map Asm.size).sum = 13 := by
  simp [Full.nativeEntryAssembly,movImm,wordBytes,Asm.size]

private theorem except_map_eq_ok_iff {source : Result α} {f : α → β} {output : β} :
    f <$> source = .ok output ↔
      ∃ input, source = .ok input ∧ f input = output := by
  cases source with
  | error failure =>
    rw [show f <$> (Except.error failure : Result α) =
      (Except.error failure : Result β) by rfl]
    simp
  | ok input =>
    rw [show f <$> (Except.ok input : Result α) =
      (Except.ok (f input) : Result β) by rfl]
    simp

private theorem except_bind_eq_ok_iff {source : Result α}
    {next : α → Result β} {output : β} :
    (source >>= next) = .ok output ↔
      ∃ input, source = .ok input ∧ next input = .ok output := by
  cases source with
  | error failure =>
    rw [show ((Except.error failure : Result α) >>= next) =
      (Except.error failure : Result β) by rfl]
    simp
  | ok input =>
    rw [show ((Except.ok input : Result α) >>= next) = next input by rfl]
    constructor
    · intro success
      exact ⟨input,rfl,success⟩
    · rintro ⟨selected,same,success⟩
      injection same with valueEq
      subst selected
      exact success

private theorem forIn_preserves_asm_prefix {α : Type}
    (front : List Asm) (items : List α)
    (step : α → List Asm → Result (ForInStep (List Asm)))
    {initial out : List Asm}
    (initialPrefix : ∃ suffix, initial = front ++ suffix)
    (stepFrame : ∀ item state control,
      step item state = .ok control →
      ∃ suffix, control.value = state ++ suffix)
    (run : forIn' items initial (fun item _ state => step item state) = .ok out) :
    ∃ suffix, out = front ++ suffix := by
  induction items generalizing initial with
  | nil =>
    change Except.ok initial = Except.ok out at run
    injection run with same
    subst out
    obtain ⟨suffix,rfl⟩ := initialPrefix
    exact ⟨suffix,rfl⟩
  | cons item items ih =>
    rw [List.forIn'_cons] at run
    cases stepped : step item initial with
    | error failure =>
      rw [stepped] at run
      change Except.error failure = Except.ok out at run
      contradiction
    | ok control =>
      obtain ⟨suffix,framed⟩ := stepFrame item initial control stepped
      cases control with
      | done next =>
        rw [stepped] at run
        change Except.ok next = Except.ok out at run
        injection run with same
        subst out
        obtain ⟨tail,rfl⟩ := initialPrefix
        exact ⟨tail ++ suffix,by simpa [List.append_assoc] using framed⟩
      | yield next =>
        rw [stepped] at run
        change (forIn' items next (fun item _ state => step item state)) =
          Except.ok out at run
        apply ih (initial := next)
        · obtain ⟨tail,rfl⟩ := initialPrefix
          exact ⟨tail ++ suffix,by simpa [List.append_assoc] using framed⟩
        · exact run

private theorem append_preserves_asm_prefix {front initial : List Asm}
    (evidence : ∃ suffix, initial = front ++ suffix) (rest : List Asm) :
    ∃ suffix, initial ++ rest = front ++ suffix := by
  obtain ⟨suffix,rfl⟩ := evidence
  exact ⟨suffix ++ rest,by simp [List.append_assoc]⟩

private theorem extension_preserves_asm_prefix {front initial whole : List Asm}
    (evidence : ∃ suffix, initial = front ++ suffix)
    (extension : ∃ rest, whole = initial ++ rest) :
    ∃ suffix, whole = front ++ suffix := by
  obtain ⟨rest,rfl⟩ := extension
  exact append_preserves_asm_prefix evidence rest

private def nativeHeapSuffix (x : SectorLisp.Cell × Nat) : List Asm :=
  let ((head,tail),i) := x
  let pointer := 32768+4*i
  let reject := 10000+i
  let common := [.label (1000+i),pushReg .si,movReg .si .ax,
    load .ax .si,cmpAx (pointerWord head),.branch .notEqual reject,
    load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual reject,
    movImm .ax pointer,popReg .si]
  let finish := [.label reject,movImm .ax pointer,popReg .si,.jump 5]
  if head == .atom 12 then
    common ++ [movImm .di (pointerWord tail),load .ax .di,.bytes [0xc3]] ++ finish
  else if head == .atom 18 then
    common ++ [movImm .di (pointerWord tail),.jump (Full.rawLabel 390)] ++ finish
  else
    common ++
      [pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail),
        .call (Full.rawLabel 223),movReg .si .ax,popReg .ax,
        movImm .ax (pointerWord head),.call (Full.rawLabel 334),
        .jump (Full.rawLabel 448)] ++ finish

private def nativeHeapStep (x : SectorLisp.Cell × Nat) (state : List Asm) :
    Result (ForInStep (List Asm)) :=
  pure (.yield (state ++ nativeHeapSuffix x))

private theorem nativeHeapStep_frame (x : SectorLisp.Cell × Nat) (state : List Asm)
    (control : ForInStep (List Asm))
    (stepped : nativeHeapStep x state = .ok control) :
    ∃ suffix, control.value = state ++ suffix := by
  unfold nativeHeapStep at stepped
  injection stepped with same
  subst control
  exact ⟨nativeHeapSuffix x,rfl⟩

private theorem compilerHeapStep_flat_eq_native (x : SectorLisp.Cell × Nat)
    (state : List Asm) :
    (if x.1.1 == .atom 12 then pure (.yield (state ++
      [.label (1000+x.2),pushReg .si,movReg .si .ax,load .ax .si,
        cmpAx (pointerWord x.1.1),.branch .notEqual (10000+x.2),
        load .ax .si 2,cmpAx (pointerWord x.1.2),
        .branch .notEqual (10000+x.2),movImm .ax (32768+4*x.2),popReg .si] ++
      [movImm .di (pointerWord x.1.2),load .ax .di,.bytes [0xc3]] ++
      [
        .label (10000+x.2),movImm .ax (32768+4*x.2),popReg .si,.jump 5]))
    else if x.1.1 == .atom 18 then pure (.yield (state ++
      [.label (1000+x.2),pushReg .si,movReg .si .ax,load .ax .si,
        cmpAx (pointerWord x.1.1),.branch .notEqual (10000+x.2),
        load .ax .si 2,cmpAx (pointerWord x.1.2),
        .branch .notEqual (10000+x.2),movImm .ax (32768+4*x.2),popReg .si] ++
      [movImm .di (pointerWord x.1.2),.jump (Full.rawLabel 390)] ++
      [
        .label (10000+x.2),movImm .ax (32768+4*x.2),popReg .si,.jump 5]))
    else pure (.yield (state ++
      [.label (1000+x.2),pushReg .si,movReg .si .ax,load .ax .si,
        cmpAx (pointerWord x.1.1),.branch .notEqual (10000+x.2),
        load .ax .si 2,cmpAx (pointerWord x.1.2),
        .branch .notEqual (10000+x.2),movImm .ax (32768+4*x.2),popReg .si] ++
      [
        pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord x.1.2),
        .call (Full.rawLabel 223),movReg .si .ax,popReg .ax,
        movImm .ax (pointerWord x.1.1),.call (Full.rawLabel 334),
        .jump (Full.rawLabel 448)] ++
      [.label (10000+x.2),
        movImm .ax (32768+4*x.2),popReg .si,.jump 5]))) = nativeHeapStep x state := by
  rcases x with ⟨⟨head,tail⟩,i⟩
  by_cases quote : head == .atom 12
  · simp [nativeHeapStep,nativeHeapSuffix,quote,List.append_assoc]
  · by_cases conditional : head == .atom 18
    · simp [nativeHeapStep,nativeHeapSuffix,quote,conditional,List.append_assoc]
    · simp [nativeHeapStep,nativeHeapSuffix,quote,conditional,List.append_assoc]

private theorem nativeHeap_forIn_member {items : List (SectorLisp.Cell × Nat)}
    {item : SectorLisp.Cell × Nat} {initial out : List Asm}
    (member : item ∈ items)
    (run : forIn' items initial (fun item _ state => nativeHeapStep item state) =
      .ok out) :
    ∃ before after, out = before ++ nativeHeapSuffix item ++ after := by
  induction items generalizing initial with
  | nil => simp at member
  | cons head tail ih =>
      rw [List.forIn'_cons] at run
      have stepped : nativeHeapStep head initial =
          .ok (.yield (initial ++ nativeHeapSuffix head)) := by
        rfl
      rw [stepped] at run
      simp only [List.mem_cons] at member
      rcases member with same | member
      · have preserved := forIn_preserves_asm_prefix
          (front := initial ++ nativeHeapSuffix item)
          (items := tail)
          (step := nativeHeapStep)
          (initial := initial ++ nativeHeapSuffix head)
          (out := out)
          (initialPrefix := ⟨[],by simp [same]⟩)
          (stepFrame := nativeHeapStep_frame)
          (run := run)
        obtain ⟨after,equal⟩ := preserved
        exact ⟨initial,after,by simpa [List.append_assoc] using equal⟩
      · exact ih member run

/-- Ordered assembly cannot move or replace the first raw stack-guard bytes
    following the fixed thirteen-byte native entry block. -/
theorem assemble_nativeEntry_stackGuard_bytes {source : Image} {layout : Layout}
    {body : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout
      (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body)) external =
        .ok (bytes,labels)) :
    (bytes.drop 13).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
  unfold assemble at assembled
  cases positioned : labelPositions layout.codeStart
      (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body)) with
  | error failure => simp [positioned] at assembled
  | ok own =>
    simp only [positioned] at assembled
    by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
    · simp [collision] at assembled
    · simp [collision] at assembled
      cases emitted : assembleBytes layout
          (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body))
          (own ++ external) with
      | error failure => simp [emitted] at assembled
      | ok result =>
        rcases result with ⟨finalOffset,finalOutput⟩
        simp [emitted] at assembled
        by_cases overflow : finalOffset > layout.codeLimit
        · simp [overflow] at assembled
        · simp [overflow] at assembled
          rcases assembled with ⟨rfl,rfl⟩
          unfold assembleBytes at emitted
          have entrySplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := Full.nativeEntryAssembly source)
            (suffix := Full.stackGuard ++ body) emitted
          obtain ⟨entryOffset,entryOutput,entryEmission,afterEntry⟩ := entrySplit
          have entrySize := assembleBytesFrom_size entryEmission
          have entryLength : entryOutput.toList.length = 13 := by
            have arraySize : entryOutput.size = 13 := by
              rw [entrySize.2]
              simp [nativeEntryAssembly_size]
            simpa using arraySize
          have guardSplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := [Asm.bytes [0x3b,0x26,0xfc,0xff]])
            (suffix := [.branch .below 3] ++ body) (by
              simpa [Full.stackGuard] using afterEntry)
          obtain ⟨guardOffset,guardOutput,guardEmission,afterGuard⟩ := guardSplit
          have guardOutputEq : guardOutput.toList = entryOutput.toList ++
              [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
                BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
            simp [assembleBytesFrom] at guardEmission
            rcases guardEmission with ⟨rfl,rfl⟩
            exact pushBytes_toList _ _
          obtain ⟨tail,finalEq⟩ := assembleBytesFrom_output_prefix afterGuard
          rw [finalEq,guardOutputEq]
          simp [entryLength]

/-- Successful relocation keeps the short conditional prefix immediately
    after the four-byte comparison.  The following near-jump bytes may depend
    on label 3, but the decoded `JB +3` itself does not. -/
theorem assemble_nativeEntry_stackGuard_trampoline_bytes {source : Image}
    {layout : Layout} {body : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (assembled : assemble layout
      (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body)) external =
        .ok (bytes,labels)) :
    (bytes.drop 13).take 12 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
        BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff] := by
  unfold assemble at assembled
  cases positioned : labelPositions layout.codeStart
      (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body)) with
  | error failure => simp [positioned] at assembled
  | ok own =>
    simp only [positioned] at assembled
    by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
    · simp [collision] at assembled
    · simp [collision] at assembled
      cases emitted : assembleBytes layout
          (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body))
          (own ++ external) with
      | error failure => simp [emitted] at assembled
      | ok result =>
        rcases result with ⟨finalOffset,finalOutput⟩
        simp [emitted] at assembled
        by_cases overflow : finalOffset > layout.codeLimit
        · simp [overflow] at assembled
        · simp [overflow] at assembled
          rcases assembled with ⟨rfl,rfl⟩
          unfold assembleBytes at emitted
          have entrySplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := Full.nativeEntryAssembly source)
            (suffix := Full.stackGuard ++ body) emitted
          obtain ⟨entryOffset,entryOutput,entryEmission,afterEntry⟩ := entrySplit
          have entrySize := assembleBytesFrom_size entryEmission
          have entryLength : entryOutput.toList.length = 13 := by
            have arraySize : entryOutput.size = 13 := by
              rw [entrySize.2]
              simp [nativeEntryAssembly_size]
            simpa using arraySize
          have guardSplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := [Asm.bytes [0x3b,0x26,0xfc,0xff]])
            (suffix := [.branch .below 3] ++ body) (by
              simpa [Full.stackGuard] using afterEntry)
          obtain ⟨guardOffset,guardOutput,guardEmission,afterGuard⟩ := guardSplit
          have guardSize := assembleBytesFrom_size guardEmission
          have entryOffsetEq : entryOffset = layout.codeStart+13 := by
            rw [entrySize.1]
            simp [nativeEntryAssembly_size]
          have guardOffsetEq : guardOffset = layout.codeStart+17 := by
            rw [guardSize.1,entryOffsetEq]
            rfl
          have guardOutputEq : guardOutput.toList = entryOutput.toList ++
              [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
                BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
            simp [assembleBytesFrom] at guardEmission
            rcases guardEmission with ⟨rfl,rfl⟩
            exact pushBytes_toList _ _
          have branchSplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := [.branch .below 3])
            (suffix := body) afterGuard
          obtain ⟨branchOffset,branchOutput,branchEmission,afterBranch⟩ := branchSplit
          cases target : lookupLabel (own ++ external) 3 with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,target] at branchEmission
          | ok address =>
            have expectedTarget : lookupLabel (own ++ external) 3 =
                .ok (layout.codeStart+11) :=
              lookupLabel_append_of_ok
                (labelPositions_nativeEntry_label3 positioned)
            have addressEq : address = layout.codeStart+11 := by
              rw [target] at expectedTarget
              injection expectedTarget
            let branchBytes := [0x72,3,0xe9,3,0,0xe9] ++
              relativeBytes address (guardOffset+8)
            have branchEncoded : encodeAsm (own ++ external) guardOffset
                (.branch .below 3) = .ok branchBytes := by
              simp [encodeAsm,target,branchBytes,branchOpcode]
            by_cases invalid : branchBytes.any (fun byte => byte > 255)
            · simp [assembleBytesFrom,branchEncoded,invalid] at branchEmission
            · simp [assembleBytesFrom,branchEncoded,invalid] at branchEmission
              rcases branchEmission with ⟨rfl,rfl⟩
              have branchOutputEq :
                  (pushBytes guardOutput branchBytes).toList =
                    guardOutput.toList ++ branchBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList _ _
              obtain ⟨tail,finalEq⟩ :=
                assembleBytesFrom_output_prefix afterBranch
              rw [finalEq,branchOutputEq,guardOutputEq]
              simp [entryLength,branchBytes,relativeBytes,wordBytes,
                guardOffsetEq,addressEq]

/-- The first six bytes of the exact trampoline are the comparison and the
    short conditional instruction. -/
theorem assemble_nativeEntry_stackGuard_branch_bytes {source : Image}
    {layout : Layout} {body : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (assembled : assemble layout
      (Full.nativeEntryAssembly source ++ (Full.stackGuard ++ body)) external =
        .ok (bytes,labels)) :
    (bytes.drop 13).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
  have whole := assemble_nativeEntry_stackGuard_trampoline_bytes assembled
  have firstSix := congrArg (List.take 6) whole
  simpa [List.take_take] using firstSix

/-- The first source-dependent jump is emitted immediately after the
    13-byte entry and 12-byte guard.  Its displacement is tied to the actual
    successful label lookup rather than guessed from a concrete image. -/
theorem assemble_nativeEntry_dispatchJump_bytes {source : Image}
    {layout : Layout} {target : Nat} {body : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout
      (Full.nativeEntryAssembly source ++
        (Full.stackGuard ++ (Asm.jump target :: body))) external =
          .ok (bytes,labels)) :
    ∃ address, lookupLabel labels target = .ok address ∧
      (bytes.drop 25).take 3 =
        ([0xe9] ++ relativeBytes address (layout.codeStart+28)).map
          (BitVec.ofNat 8) := by
  unfold assemble at assembled
  cases positioned : labelPositions layout.codeStart
      (Full.nativeEntryAssembly source ++
        (Full.stackGuard ++ (Asm.jump target :: body))) with
  | error failure => simp [positioned] at assembled
  | ok own =>
    simp only [positioned] at assembled
    by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
    · simp [collision] at assembled
    · simp [collision] at assembled
      cases emitted : assembleBytes layout
          (Full.nativeEntryAssembly source ++
            (Full.stackGuard ++ (Asm.jump target :: body)))
          (own ++ external) with
      | error failure => simp [emitted] at assembled
      | ok result =>
        rcases result with ⟨finalOffset,finalOutput⟩
        simp [emitted] at assembled
        by_cases overflow : finalOffset > layout.codeLimit
        · simp [overflow] at assembled
        · simp [overflow] at assembled
          rcases assembled with ⟨rfl,rfl⟩
          unfold assembleBytes at emitted
          have fixedSplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := Full.nativeEntryAssembly source ++ Full.stackGuard)
            (suffix := Asm.jump target :: body) (by
              simpa [List.append_assoc] using emitted)
          obtain ⟨jumpOffset,fixedOutput,fixedEmission,afterFixed⟩ := fixedSplit
          have fixedSize := assembleBytesFrom_size fixedEmission
          have jumpOffsetEq : jumpOffset = layout.codeStart+25 := by
            rw [fixedSize.1]
            simp [nativeEntryAssembly_size,Full.stackGuard,Asm.size]
          have fixedLength : fixedOutput.toList.length = 25 := by
            have arraySize : fixedOutput.size = 25 := by
              rw [fixedSize.2]
              simp [nativeEntryAssembly_size,Full.stackGuard,Asm.size]
            simpa using arraySize
          have jumpSplit := assembleBytesFrom_append
            (labels := own ++ external)
            (front := [Asm.jump target])
            (suffix := body) afterFixed
          obtain ⟨afterJumpOffset,jumpOutput,jumpEmission,afterJump⟩ := jumpSplit
          cases found : lookupLabel (own ++ external) target with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,found] at jumpEmission
          | ok address =>
            let jumpBytes := [0xe9] ++
              relativeBytes address (jumpOffset+3)
            have jumpEncoded : encodeAsm (own ++ external) jumpOffset
                (.jump target) = .ok jumpBytes := by
              simp [encodeAsm,found,jumpBytes]
            by_cases invalid : jumpBytes.any (fun byte => byte > 255)
            · simp [assembleBytesFrom,jumpEncoded,invalid] at jumpEmission
            · simp [assembleBytesFrom,jumpEncoded,invalid] at jumpEmission
              rcases jumpEmission with ⟨rfl,rfl⟩
              have jumpOutputEq :
                  (pushBytes fixedOutput jumpBytes).toList =
                    fixedOutput.toList ++ jumpBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList _ _
              obtain ⟨tail,finalEq⟩ :=
                assembleBytesFrom_output_prefix afterJump
              refine ⟨address,rfl,?_⟩
              rw [finalEq,jumpOutputEq]
              simp [fixedLength,jumpBytes,jumpOffsetEq,relativeBytes,wordBytes]

/-- The fixed guard bytes at native label 4 decode as the intended unsigned
    stack-pointer comparison against the absolute data word at `0xfffc`. -/
theorem nativeLabel4_cmp_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x3b,0x26,0xfc,0xff] ++ suffix) =
      some (.base (.base (.base (.core (.alu .cmp (.reg .sp)
        (.memory ⟨none,none,BitVec.ofNat 16 0xfffc,.ds⟩))))),4) := by
  rfl

/-- The imperative heap loop only appends node cases, so every successful
    source-dependent body retains its initial stack guard verbatim. -/
theorem buildNativeAssemblyBody_stackGuard_prefix {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ body, items = Full.stackGuard ++ body := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq
  subst items
  have preserved := forIn_preserves_asm_prefix
    (front := Full.stackGuard)
    (items := source.initialHeap.toList.zipIdx)
    (step := nativeHeapStep)
    (initial := Full.stackGuard ++
      Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
        (dispatch ++ [Asm.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
          .branch .notSign (Full.rawLabel 374),.jump (Full.rawLabel 415)]))
    (out := afterNodes)
    (initialPrefix := ⟨_,rfl⟩)
    (stepFrame := nativeHeapStep_frame)
    (run := loop)
  apply extension_preserves_asm_prefix preserved
  simp only [List.append_assoc]
  apply Exists.intro
  rfl

/-- The first source-dependent instruction after the fixed stack guard is the
    jump to the balanced dispatch tree selected from the source heap size. -/
theorem buildNativeAssemblyBody_dispatchJump_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ body, items = Full.stackGuard ++
      (Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) :: body) := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq
  subst items
  let front := Full.stackGuard ++
    [Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size))]
  have preserved := forIn_preserves_asm_prefix
    (front := front)
    (items := source.initialHeap.toList.zipIdx)
    (step := nativeHeapStep)
    (initial := Full.stackGuard ++
      Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
        (dispatch ++ [Asm.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
          .branch .notSign (Full.rawLabel 374),.jump (Full.rawLabel 415)]))
    (out := afterNodes)
    (initialPrefix := ⟨dispatch ++
      [Asm.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
        .branch .notSign (Full.rawLabel 374),.jump (Full.rawLabel 415)],by
          simp [front,List.append_assoc]⟩)
    (stepFrame := nativeHeapStep_frame)
    (run := loop)
  obtain ⟨suffix,equal⟩ := preserved
  rw [equal]
  simp only [front,List.append_assoc]
  apply Exists.intro
  rfl

/-- A successful source-dependent builder retains the complete balanced
    dispatch tree immediately after its entry jump.  This exposes the tree's
    structural proof object instead of recovering it from sample bytes. -/
theorem buildNativeAssemblyBody_dispatchTree_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ dispatch body,
      Full.dispatchTree (source.initialHeap.size+1)
          (List.range source.initialHeap.size) = .ok dispatch ∧
      items = Full.stackGuard ++
        (Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
          (dispatch ++ body)) := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq with finalEq
  let front := Full.stackGuard ++
    (Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
      dispatch)
  have preserved := forIn_preserves_asm_prefix
    (front := front)
    (items := source.initialHeap.toList.zipIdx)
    (step := nativeHeapStep)
    (initial := Full.stackGuard ++
      Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
        (dispatch ++ [Asm.label 5,testReg .ax,
          .branch .equal (Full.rawLabel 468),
          .branch .notSign (Full.rawLabel 374),
          .jump (Full.rawLabel 415)]))
    (out := afterNodes)
    (initialPrefix := ⟨[Asm.label 5,testReg .ax,
      .branch .equal (Full.rawLabel 468),
      .branch .notSign (Full.rawLabel 374),
      .jump (Full.rawLabel 415)],by simp [front,List.append_assoc]⟩)
    (stepFrame := nativeHeapStep_frame)
    (run := loop)
  have extended : ∃ body, items = front ++ body := by
    apply extension_preserves_asm_prefix preserved
    rw [← finalEq]
    simp only [List.append_assoc]
    apply Exists.intro
    rfl
  obtain ⟨body,equal⟩ := extended
  refine ⟨dispatch,body,tree,?_⟩
  simpa [front,List.append_assoc] using equal

/-- The common fallback label follows the complete dispatch tree, including
    when that tree is empty.  This prefix is also the base case for empty
    recursive subtrees. -/
theorem buildNativeAssemblyBody_label5_prefix {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++
      [.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
        .branch .notSign (Full.rawLabel 374),
        .jump (Full.rawLabel 415)] ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq with finalEq
  let before := Full.stackGuard ++
    [Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size))] ++ dispatch
  let head := [.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
    .branch .notSign (Full.rawLabel 374),.jump (Full.rawLabel 415)]
  let front := before ++ head
  have preserved := forIn_preserves_asm_prefix
    (front := front)
    (items := source.initialHeap.toList.zipIdx)
    (step := nativeHeapStep)
    (initial := Full.stackGuard ++
      Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
        (dispatch ++ [Asm.label 5,testReg .ax,
          .branch .equal (Full.rawLabel 468),
          .branch .notSign (Full.rawLabel 374),
          .jump (Full.rawLabel 415)]))
    (out := afterNodes)
    (initialPrefix := ⟨[],by
      simp [front,before,head,List.append_assoc]⟩)
    (stepFrame := nativeHeapStep_frame)
    (run := loop)
  have extended : ∃ suffix, items = front ++ suffix := by
    apply extension_preserves_asm_prefix preserved
    rw [← finalEq]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,equal⟩ := extended
  exact ⟨before,suffix,by simpa [front,head,List.append_assoc] using equal⟩

/-- The source-cell body shared by every specialization.  This is the full
    generated header check, through both mismatch branches and the restored
    source pointer. -/
def nativeSourceCellHead (head tail : SectorLisp.Ptr) (node : Nat) : List Asm :=
  let pointer := 32768+4*node
  let reject := 10000+node
  [.label (1000+node),pushReg .si,movReg .si .ax,
    load .ax .si,cmpAx (pointerWord head),.branch .notEqual reject,
    load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual reject,
    movImm .ax pointer,popReg .si]

/-- Structural provenance for every bounded source cell.  The proof follows
    membership in the compiler's `initialHeap.toList.zipIdx` loop, so it is
    uniform in the heap size and does not enumerate any depth or node. -/
theorem buildNativeAssemblyBody_sourceNode_prefix {source : Image}
    {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ head tail before after,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      items = before ++ nativeSourceCellHead head tail node ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq with finalEq
  let cell := source.initialHeap[node]
  have cellGet : source.initialHeap.toList[node]? = some cell := by
    simp [cell,nodeBound]
  have member : (cell,node) ∈ source.initialHeap.toList.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact cellGet
  obtain ⟨before,after,loopShape⟩ :=
    nativeHeap_forIn_member member loop
  rcases cell with ⟨head,tail⟩
  have suffixShape : ∃ rest,
      nativeHeapSuffix ((head,tail),node) =
        nativeSourceCellHead head tail node ++ rest := by
    by_cases quote : head == .atom 12
    · refine ⟨[movImm .di (pointerWord tail),load .ax .di,.bytes [0xc3]] ++
          [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5],?_⟩
      simp [nativeHeapSuffix,nativeSourceCellHead,quote,List.append_assoc]
    · by_cases conditional : head == .atom 18
      · refine ⟨[movImm .di (pointerWord tail),.jump (Full.rawLabel 390)] ++
            [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5],?_⟩
        simp [nativeHeapSuffix,nativeSourceCellHead,quote,conditional,
          List.append_assoc]
      · refine ⟨[pushReg .dx,pushReg .cx,pushReg .ax,
            movImm .di (pointerWord tail),.call (Full.rawLabel 223),
            movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),
            .call (Full.rawLabel 334),.jump (Full.rawLabel 448)] ++
            [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5],?_⟩
        simp [nativeHeapSuffix,nativeSourceCellHead,quote,conditional,
          List.append_assoc]
  obtain ⟨rest,suffixEq⟩ := suffixShape
  have finalPrefix : afterNodes <+: items := by
    rw [← finalEq]
    simp
  obtain ⟨suffix,itemsShape⟩ := finalPrefix
  refine ⟨head,tail,before,rest ++ after ++ suffix,cellGet,?_⟩
  rw [← itemsShape,loopShape,suffixEq]
  simp [List.append_assoc]

/-- Lift per-node loop provenance through the fixed native entry block. -/
theorem buildNativeAssembly_sourceNode_prefix {source : Image}
    {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ head tail before after,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      items = before ++ nativeSourceCellHead head tail node ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
      rw [bodyResult] at built
      injection built with itemsEq
      obtain ⟨head,tail,before,after,cell,bodyEq⟩ :=
        buildNativeAssemblyBody_sourceNode_prefix nodeBound bodyResult
      refine ⟨head,tail,Full.nativeEntryAssembly source ++ before,after,cell,?_⟩
      rw [← itemsEq,bodyEq]
      simp [List.append_assoc]

/-- Every bounded node also retains its shared reject tail, independently of
the specialization emitted between the source-cell head and this label. -/
theorem buildNativeAssemblyBody_sourceNode_reject_prefix {source : Image}
    {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5] ++
        after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  simp only [compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq with finalEq
  let cell := source.initialHeap[node]
  have cellGet : source.initialHeap.toList[node]? = some cell := by
    simp [cell,nodeBound]
  have member : (cell,node) ∈ source.initialHeap.toList.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact cellGet
  obtain ⟨before,after,loopShape⟩ :=
    nativeHeap_forIn_member member loop
  rcases cell with ⟨head,tail⟩
  let finish : List Asm :=
    [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]
  have suffixShape : ∃ middle,
      nativeHeapSuffix ((head,tail),node) = middle ++ finish := by
    by_cases quote : head == .atom 12
    · refine ⟨nativeSourceCellHead head tail node ++
          [movImm .di (pointerWord tail),load .ax .di,.bytes [0xc3]],?_⟩
      simp [nativeHeapSuffix,nativeSourceCellHead,finish,quote,
        List.append_assoc]
    · by_cases conditional : head == .atom 18
      · refine ⟨nativeSourceCellHead head tail node ++
            [movImm .di (pointerWord tail),.jump (Full.rawLabel 390)],?_⟩
        simp [nativeHeapSuffix,nativeSourceCellHead,finish,quote,conditional,
          List.append_assoc]
      · refine ⟨nativeSourceCellHead head tail node ++
            [pushReg .dx,pushReg .cx,pushReg .ax,
              movImm .di (pointerWord tail),.call (Full.rawLabel 223),
              movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),
              .call (Full.rawLabel 334),.jump (Full.rawLabel 448)],?_⟩
        simp [nativeHeapSuffix,nativeSourceCellHead,finish,quote,conditional,
          List.append_assoc]
  obtain ⟨middle,suffixEq⟩ := suffixShape
  have finalPrefix : afterNodes <+: items := by
    rw [← finalEq]
    simp
  obtain ⟨suffix,itemsShape⟩ := finalPrefix
  refine ⟨before ++ middle,after ++ suffix,?_⟩
  rw [← itemsShape,loopShape,suffixEq]
  simp [finish,List.append_assoc]

theorem buildNativeAssembly_sourceNode_reject_prefix {source : Image}
    {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5] ++
        after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
      rw [bodyResult] at built
      injection built with itemsEq
      obtain ⟨before,after,bodyEq⟩ :=
        buildNativeAssemblyBody_sourceNode_reject_prefix nodeBound bodyResult
      refine ⟨Full.nativeEntryAssembly source ++ before,after,?_⟩
      rw [← itemsEq,bodyEq]
      simp [List.append_assoc]

/-- The complete native assembly retains both fixed prefixes: the entry block,
    followed immediately by the first stack guard. -/
theorem buildNativeAssembly_stackGuard_prefix {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ body, items = Full.nativeEntryAssembly source ++
      (Full.stackGuard ++ body) := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure =>
    rw [bodyResult] at built
    contradiction
  | ok nativeBody =>
    rw [bodyResult] at built
    injection built with itemsEq
    obtain ⟨body,bodyEq⟩ :=
      buildNativeAssemblyBody_stackGuard_prefix bodyResult
    exact ⟨body,itemsEq.symm.trans (congrArg
      (Full.nativeEntryAssembly source ++ ·) bodyEq)⟩

theorem buildNativeAssembly_dispatchJump_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ body, items = Full.nativeEntryAssembly source ++
      (Full.stackGuard ++
        (Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) :: body)) := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure =>
    rw [bodyResult] at built
    contradiction
  | ok nativeBody =>
    rw [bodyResult] at built
    injection built with itemsEq
    obtain ⟨body,bodyEq⟩ :=
      buildNativeAssemblyBody_dispatchJump_prefix bodyResult
    exact ⟨body,itemsEq.symm.trans (congrArg
      (Full.nativeEntryAssembly source ++ ·) bodyEq)⟩

theorem buildNativeAssembly_dispatchTree_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ dispatch body,
      Full.dispatchTree (source.initialHeap.size+1)
          (List.range source.initialHeap.size) = .ok dispatch ∧
      items = Full.nativeEntryAssembly source ++
        (Full.stackGuard ++
          (Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size)) ::
            (dispatch ++ body))) := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure =>
    rw [bodyResult] at built
    contradiction
  | ok nativeBody =>
    rw [bodyResult] at built
    injection built with itemsEq
    obtain ⟨dispatch,body,tree,bodyEq⟩ :=
      buildNativeAssemblyBody_dispatchTree_prefix bodyResult
    refine ⟨dispatch,body,tree,itemsEq.symm.trans ?_⟩
    exact congrArg (Full.nativeEntryAssembly source ++ ·) bodyEq

/-- Every successful assembly emitted by the native builder contains the
    exact four-byte comparison at the beginning of native label 4. -/
theorem buildNativeAssembly_stackGuard_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    (bytes.drop 13).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_stackGuard_prefix built
  exact assemble_nativeEntry_stackGuard_bytes assembled

theorem buildNativeAssembly_dispatchJump_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ address,
      lookupLabel labels
          (Full.dispatchLabel (List.range source.initialHeap.size)) = .ok address ∧
      (bytes.drop 25).take 3 =
        ([0xe9] ++ relativeBytes address (layout.codeStart+28)).map
          (BitVec.ofNat 8) := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_dispatchJump_prefix built
  exact assemble_nativeEntry_dispatchJump_bytes assembled

/-- Builder-level specialization including the `JB +3` bytes that immediately
    follow the comparison. -/
theorem buildNativeAssembly_stackGuard_branch_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    (bytes.drop 13).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_stackGuard_prefix built
  exact assemble_nativeEntry_stackGuard_branch_bytes assembled

theorem buildNativeAssembly_stackGuard_trampoline_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    (bytes.drop 13).take 12 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
        BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff] := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_stackGuard_prefix built
  exact assemble_nativeEntry_stackGuard_trampoline_bytes assembled

set_option maxHeartbeats 1000000 in
theorem compileImage_stackGuardBytes_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      (image.code.drop 13).take 4 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff]) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_stackGuard_bytes]

/-- Successful image compilation preserves the fixed label-4 guard in the
    published native-code byte list. -/
theorem compileImage_stackGuardBytes {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    (image.code.drop 13).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      (output.code.drop 13).take 4 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff])
    (compileImage_stackGuardBytes_satisfies source) compiled

/-- The same guard-byte certificate, lifted through source preparation to the
    public full compiler. -/
theorem fullCompile_stackGuardBytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    (image.code.drop 13).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_stackGuardBytes compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_stackGuardBranchBytes_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      (image.code.drop 13).take 6 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
          BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03]) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_stackGuard_branch_bytes]

theorem compileImage_stackGuardBranchBytes {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    (image.code.drop 13).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      (output.code.drop 13).take 6 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
          BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03])
    (compileImage_stackGuardBranchBytes_satisfies source) compiled

theorem fullCompile_stackGuardBranchBytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    (image.code.drop 13).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_stackGuardBranchBytes compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_stackGuardTrampolineBytes_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      (image.code.drop 13).take 12 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
          BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
          BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
          BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
          BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff]) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_stackGuard_trampoline_bytes]

theorem compileImage_stackGuardTrampolineBytes {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    (image.code.drop 13).take 12 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
        BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff] :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      (output.code.drop 13).take 12 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
          BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
          BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
          BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
          BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff])
    (compileImage_stackGuardTrampolineBytes_satisfies source) compiled

theorem fullCompile_stackGuardTrampolineBytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    (image.code.drop 13).take 12 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
        BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff] := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_stackGuardTrampolineBytes compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_dispatchJump_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      ∃ address,
        lookupLabel image.labels
            (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok address ∧
        (image.code.drop 25).take 3 =
          ([0xe9] ++ relativeBytes address (image.entry+28)).map
            (BitVec.ofNat 8)) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_dispatchJump_bytes]

theorem compileImage_dispatchJump {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    ∃ address,
      lookupLabel image.labels
          (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok address ∧
      (image.code.drop 25).take 3 =
        ([0xe9] ++ relativeBytes address (image.entry+28)).map
          (BitVec.ofNat 8) :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      ∃ address,
        lookupLabel output.labels
            (Full.dispatchLabel (List.range output.initialHeap.size)) = .ok address ∧
        (output.code.drop 25).take 3 =
          ([0xe9] ++ relativeBytes address (output.entry+28)).map
            (BitVec.ofNat 8))
    (compileImage_dispatchJump_satisfies source) compiled

theorem fullCompile_dispatchJump {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ address,
      lookupLabel image.labels
          (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok address ∧
      (image.code.drop 25).take 3 =
        ([0xe9] ++ relativeBytes address (image.entry+28)).map
          (BitVec.ofNat 8) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_dispatchJump compiled

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.assemble_nativeEntry_stackGuard_bytes
#print axioms SlispCompiler.Correctness.nativeLabel4_cmp_decode
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_stackGuard_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssembly_stackGuard_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssembly_stackGuard_bytes
#print axioms SlispCompiler.Correctness.compileImage_stackGuardBytes
#print axioms SlispCompiler.Correctness.fullCompile_stackGuardBytes
#print axioms SlispCompiler.Correctness.assemble_nativeEntry_stackGuard_branch_bytes
#print axioms SlispCompiler.Correctness.buildNativeAssembly_stackGuard_branch_bytes
#print axioms SlispCompiler.Correctness.compileImage_stackGuardBranchBytes
#print axioms SlispCompiler.Correctness.fullCompile_stackGuardBranchBytes
#print axioms SlispCompiler.Correctness.assemble_nativeEntry_stackGuard_trampoline_bytes
#print axioms SlispCompiler.Correctness.buildNativeAssembly_stackGuard_trampoline_bytes
#print axioms SlispCompiler.Correctness.compileImage_stackGuardTrampolineBytes
#print axioms SlispCompiler.Correctness.fullCompile_stackGuardTrampolineBytes
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_dispatchJump_prefix
#print axioms SlispCompiler.Correctness.assemble_nativeEntry_dispatchJump_bytes
#print axioms SlispCompiler.Correctness.buildNativeAssembly_dispatchJump_bytes
#print axioms SlispCompiler.Correctness.compileImage_dispatchJump
#print axioms SlispCompiler.Correctness.fullCompile_dispatchJump
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_label5_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_sourceNode_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssembly_sourceNode_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_sourceNode_reject_prefix
#print axioms SlispCompiler.Correctness.buildNativeAssembly_sourceNode_reject_prefix
