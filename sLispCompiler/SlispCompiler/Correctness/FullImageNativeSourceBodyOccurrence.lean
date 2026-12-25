import SlispCompiler.Correctness.FullImageAssemblerLiteralWindow
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
private theorem except_bind_eq_ok_iff {α β : Type} {source : Result α}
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

/-- The actual body variants emitted for every source node. -/
def nativeSourceCellBody (head tail : Ptr) : List Asm :=
  if head == .atom 12 then [movImm .di (pointerWord tail),load .ax .di,.bytes [0xc3]]
  else if head == .atom 18 then [movImm .di (pointerWord tail),.jump (Full.rawLabel 390)]
  else [pushReg .dx,pushReg .cx,pushReg .ax,movImm .di (pointerWord tail),.call (Full.rawLabel 223),
    movReg .si .ax,popReg .ax,movImm .ax (pointerWord head),.call (Full.rawLabel 334),.jump (Full.rawLabel 448)]
/-- Full source-loop occurrence includes the actual specialization and reject
suffix. It covers all nodes and all body variants, uniformly in heap size. -/
theorem buildNativeAssemblyBody_sourceNode_complete {source : Image} {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssemblyBody source layout=.ok items) :
    ∃ head tail before after,source.initialHeap.toList[node]?=some (head,tail) ∧
      items=before++nativeSourceCellHead head tail node++nativeSourceCellBody head tail++
        [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range,compilerHeapStep_flat_eq_native] at built
  rw [except_bind_eq_ok_iff] at built
  obtain ⟨dispatch,tree,mapped⟩ := built
  rw [except_bind_eq_ok_iff] at mapped
  obtain ⟨afterNodes,loop,itemsEq⟩ := mapped
  injection itemsEq with finalEq
  let cell := source.initialHeap[node]
  have cellGet : source.initialHeap.toList[node]?=some cell := by simp [cell,nodeBound]
  have member : (cell,node)∈source.initialHeap.toList.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?];exact cellGet
  obtain ⟨before,after,loopShape⟩ := nativeHeap_forIn_member member loop
  rcases cell with ⟨head,tail⟩
  have suffixShape : nativeHeapSuffix ((head,tail),node)=nativeSourceCellHead head tail node++nativeSourceCellBody head tail++
      [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5] := by
    by_cases quote : head == .atom 12
    · simp [nativeHeapSuffix,nativeSourceCellHead,nativeSourceCellBody,quote,List.append_assoc]
    · by_cases conditional : head == .atom 18 <;>
        simp [nativeHeapSuffix,nativeSourceCellHead,nativeSourceCellBody,quote,conditional,List.append_assoc]
  have finalPrefix : afterNodes<+:items := by rw [←finalEq];simp
  obtain ⟨suffix,itemsShape⟩ := finalPrefix
  refine ⟨head,tail,before,after++suffix,cellGet,?_⟩
  rw [←itemsShape,loopShape,suffixShape];simp [List.append_assoc]
/-- Lift complete body occurrence through the fixed native entry assembly. -/
theorem buildNativeAssembly_sourceNode_complete {source : Image} {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node<source.initialHeap.size) (built : Full.buildNativeAssembly source layout=.ok items) :
    ∃ head tail before after,source.initialHeap.toList[node]?=some (head,tail) ∧
      items=before++nativeSourceCellHead head tail node++nativeSourceCellBody head tail++
        [.label (10000+node),movImm .ax (32768+4*node),popReg .si,.jump 5]++after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built;contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    obtain ⟨head,tail,before,after,cell,bodyEq⟩ := buildNativeAssemblyBody_sourceNode_complete nodeBound bodyResult
    refine ⟨head,tail,Full.nativeEntryAssembly source++before,after,cell,?_⟩
    rw [←itemsEq,bodyEq];simp [List.append_assoc]
end SlispCompiler.Correctness
