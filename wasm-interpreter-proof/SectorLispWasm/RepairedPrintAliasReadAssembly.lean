import SectorLispWasm.RepairedOriginalReadTree
import SectorLispWasm.RepairedPrintAliasObservedShell
import SectorLispWasm.InitialSource
import SectorLisp.AssemblyReadInvariant
import SectorLispWasm.RepairedParseBoundary

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.PrintAliasReadAssembly
open X86 AssemblyReader PrintAliasContext
open RepairedReader
open OriginalReadWords (key)
private abbrev context := browserReaderContext

private theorem header_bytes : PrintAliasInput.headerBytes=[40,65,84,79,77,32,40,80,82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] := by decide +kernel

private def queue (bytes : List Byte) (tail : List BiosKey) : List BiosKey := bytes.map key++tail
private def start (tail : List BiosKey) : ReaderState :=
  InitialSource.reader ⟨PrintAliasInput.headerBytes.map key++tail,[]⟩

private theorem scan_open (st : ReaderState) (next : BiosKey) (remaining : List BiosKey)
    (space : st.pending.toNat≤32) (input : st.eval.world.keys=key (40:Byte)::next::remaining) :
    scanToken st.pending [] st.eval.world.keys=
      some ⟨[BitVec.ofNat 8 40],normalizeEchoByte next.ascii,next,remaining,2⟩ := by
  have more : tokenDecisionTarget st.pending (normalizeEchoByte (key (40:Byte)).ascii)=88 := by
    simp [tokenDecisionTarget,space]
  rw [input,scan_token_more _ _ _ _ more]
  simp only [appendTokenByte,ite_eq_left space]
  change (scanToken (40:Byte) [] (next::remaining)).map
    (fun result=>{result with consumed:=result.consumed+1})=_
  rw [OriginalReadWords.scan_punctuation (40:Byte) next remaining (by decide) (by decide)]
  rfl

private theorem not_closing {st : ReaderState} {result : TokenScanResult}
    (scanned : scanToken st.pending [] st.eval.world.keys=some result)
    (different : result.token≠[BitVec.ofNat 8 41]) : OriginalReadTree.NotClosing st := by
  intro other found
  have same : other=result := Option.some.inj (found.symm.trans scanned)
  simpa only [same] using different

private def r1 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 40],65,key 65,queue [84,79,77,32,40,80,82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail,2⟩
private def s1 (tail : List BiosKey) : ReaderState :=
  scanState context (start tail) (r1 tail)

private def r2 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 65,BitVec.ofNat 8 84,BitVec.ofNat 8 79,BitVec.ofNat 8 77],32,key 32,queue [40,80,82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail,4⟩
private def s2 (tail : List BiosKey) : ReaderState :=
  internState (scanState context (s1 tail) (r2 tail)) [65,84,79,77]

private def r3 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 40],80,key 80,queue [82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail,2⟩
private def s3 (tail : List BiosKey) : ReaderState :=
  scanState context (s2 tail) (r3 tail)

private def r4 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 80,BitVec.ofNat 8 82,BitVec.ofNat 8 73,BitVec.ofNat 8 78,BitVec.ofNat 8 84],32,key 32,queue [40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail,5⟩
private def s4 (tail : List BiosKey) : ReaderState :=
  internState (scanState context (s3 tail) (r4 tail)) [80,82,73,78,84]

private def r5 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 40],81,key 81,queue [85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail,2⟩
private def s5 (tail : List BiosKey) : ReaderState :=
  scanState context (s4 tail) (r5 tail)

private def r6 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 81,BitVec.ofNat 8 85,BitVec.ofNat 8 79,BitVec.ofNat 8 84,BitVec.ofNat 8 69],32,key 32,queue [69,81,41,41,32,40,81,85,79,84,69,32] tail,5⟩
private def s6 (tail : List BiosKey) : ReaderState :=
  internState (scanState context (s5 tail) (r6 tail)) [81,85,79,84,69]

private def r7 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 69,BitVec.ofNat 8 81],41,key 41,queue [41,32,40,81,85,79,84,69,32] tail,3⟩
private def s7 (tail : List BiosKey) : ReaderState :=
  internState (scanState context (s6 tail) (r7 tail)) [69,81]

private def r8 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 41],41,key 41,queue [32,40,81,85,79,84,69,32] tail,1⟩
private def s8 (tail : List BiosKey) : ReaderState :=
  allocState (allocState (scanState context (s7 tail) (r8 tail)) (.atom 47) (.atom 0)) (.atom 12) (.cell 0)

private def r9 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 41],32,key 32,queue [40,81,85,79,84,69,32] tail,1⟩
private def s9 (tail : List BiosKey) : ReaderState :=
  allocState (allocState (scanState context (s8 tail) (r9 tail)) (.cell 1) (.atom 0)) (.atom 28) (.cell 2)

private def r10 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 40],81,key 81,queue [85,79,84,69,32] tail,2⟩
private def s10 (tail : List BiosKey) : ReaderState :=
  scanState context (s9 tail) (r10 tail)

private def r11 (tail : List BiosKey) : TokenScanResult :=
  ⟨[BitVec.ofNat 8 81,BitVec.ofNat 8 85,BitVec.ofNat 8 79,BitVec.ofNat 8 84,BitVec.ofNat 8 69],32,key 32,queue [] tail,5⟩
private def s11 (tail : List BiosKey) : ReaderState :=
  internState (scanState context (s10 tail) (r11 tail)) [81,85,79,84,69]

private theorem scan1 (tail : List BiosKey) :
  scanToken (start tail).pending [] (start tail).eval.world.keys=some (r1 tail) := by
  apply scan_open (start tail) (key (65:Byte)) (queue [84,79,77,32,40,80,82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail)
  · change (0:Byte).toNat≤32
    decide
  · change PrintAliasInput.headerBytes.map key++tail=_
    rw [header_bytes]
    rfl

private theorem scan2 (tail : List BiosKey) :
  scanToken (s1 tail).pending [] (s1 tail).eval.world.keys=some (r2 tail) := by
  exact OriginalReadWords.scan_buffered_word (65:Byte) [] [84,79,77] (32:Byte) (queue [40,80,82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail) (by decide) (by decide) (by decide) (by decide)

private theorem scan3 (tail : List BiosKey) :
  scanToken (s2 tail).pending [] (s2 tail).eval.world.keys=some (r3 tail) := by
  apply scan_open (s2 tail) (key (80:Byte)) (queue [82,73,78,84,32,40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail)
  · change (32:Byte).toNat≤32
    decide
  · rfl

private theorem scan4 (tail : List BiosKey) :
  scanToken (s3 tail).pending [] (s3 tail).eval.world.keys=some (r4 tail) := by
  exact OriginalReadWords.scan_buffered_word (80:Byte) [] [82,73,78,84] (32:Byte) (queue [40,81,85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail) (by decide) (by decide) (by decide) (by decide)

private theorem scan5 (tail : List BiosKey) :
  scanToken (s4 tail).pending [] (s4 tail).eval.world.keys=some (r5 tail) := by
  apply scan_open (s4 tail) (key (81:Byte)) (queue [85,79,84,69,32,69,81,41,41,32,40,81,85,79,84,69,32] tail)
  · change (32:Byte).toNat≤32
    decide
  · rfl

private theorem scan6 (tail : List BiosKey) :
  scanToken (s5 tail).pending [] (s5 tail).eval.world.keys=some (r6 tail) := by
  exact OriginalReadWords.scan_buffered_word (81:Byte) [] [85,79,84,69] (32:Byte) (queue [69,81,41,41,32,40,81,85,79,84,69,32] tail) (by decide) (by decide) (by decide) (by decide)

private theorem scan7 (tail : List BiosKey) :
  scanToken (s6 tail).pending [] (s6 tail).eval.world.keys=some (r7 tail) := by
  exact OriginalReadWords.scan_word (32:Byte) [69,81] (41:Byte) (queue [41,32,40,81,85,79,84,69,32] tail) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem scan8 (tail : List BiosKey) :
  scanToken (s7 tail).pending [] (s7 tail).eval.world.keys=some (r8 tail) := by
  exact OriginalReadWords.scan_punctuation (41:Byte) (key (41:Byte)) (queue [32,40,81,85,79,84,69,32] tail) (by decide) (by decide)

private theorem scan9 (tail : List BiosKey) :
  scanToken (s8 tail).pending [] (s8 tail).eval.world.keys=some (r9 tail) := by
  exact OriginalReadWords.scan_punctuation (41:Byte) (key (32:Byte)) (queue [40,81,85,79,84,69,32] tail) (by decide) (by decide)

private theorem scan10 (tail : List BiosKey) :
  scanToken (s9 tail).pending [] (s9 tail).eval.world.keys=some (r10 tail) := by
  apply scan_open (s9 tail) (key (81:Byte)) (queue [85,79,84,69,32] tail)
  · change (32:Byte).toNat≤32
    decide
  · rfl

private theorem scan11 (tail : List BiosKey) :
  scanToken (s10 tail).pending [] (s10 tail).eval.world.keys=some (r11 tail) := by
  exact OriginalReadWords.scan_buffered_word (81:Byte) [] [85,79,84,69] (32:Byte) (queue [] tail) (by decide) (by decide) (by decide) (by decide)

/-- The actual fixed prefix reads ATOM and the PRINT/QUOTE/EQ argument,
    retaining an arbitrary remaining BIOS queue. No complete READ is assumed. -/
private theorem prefix_sources (tail : List BiosKey) :
    ReadCost context (s1 tail) (s2 tail) (.atom 50) (scanEvents context (s1 tail) (r2 tail)) 5 ∧
    ∃ printEvents,ReadCost context (s2 tail) (s9 tail) (.cell 3) printEvents 34 ∧
    ReadCost context (s10 tail) (s11 tail) (.atom 12) (scanEvents context (s10 tail) (r11 tail)) 6 := by
  have atomHead := ReadCost.token (context:=context) (scan2 tail)
    (ReadObjectCost.atom (by change [(65:Byte),84,79,77]≠[BitVec.ofNat 8 40];decide)
      (by change [(65:Byte),84,79,77]≠[];decide))
  have printHead := ReadCost.token (context:=context) (scan4 tail)
    (ReadObjectCost.atom (by change [(80:Byte),82,73,78,84]≠[BitVec.ofNat 8 40];decide)
      (by change [(80:Byte),82,73,78,84]≠[];decide))
  have quoteHead := ReadCost.token (context:=context) (scan6 tail)
    (ReadObjectCost.atom (by change [(81:Byte),85,79,84,69]≠[BitVec.ofNat 8 40];decide)
      (by change [(81:Byte),85,79,84,69]≠[];decide))
  have eqHead := ReadCost.token (context:=context) (scan7 tail)
    (ReadObjectCost.atom (by change [(69:Byte),81]≠[BitVec.ofNat 8 40];decide)
      (by change [(69:Byte),81]≠[];decide))
  have quoteNil := ReadListCost.nil (context:=context) (scan8 tail) rfl
  have quoteTail := OriginalReadCompose.list_cons_from_read context eqHead quoteNil
    (not_closing (scan7 tail) (by change [(69:Byte),81]≠[BitVec.ofNat 8 41];decide))
  have quoteList := OriginalReadCompose.list_cons_from_read context quoteHead quoteTail
    (not_closing (scan6 tail) (by change [(81:Byte),85,79,84,69]≠[BitVec.ofNat 8 41];decide))
  have quoteRead := ReadCost.token (scan5 tail) (ReadObjectCost.opening quoteList)
  have printNil := ReadListCost.nil (context:=context) (scan9 tail) rfl
  have printTail := OriginalReadCompose.list_cons_from_read context quoteRead printNil
    (not_closing (scan5 tail) (by change [(40:Byte)]≠[BitVec.ofNat 8 41];decide))
  have printList := OriginalReadCompose.list_cons_from_read context printHead printTail
    (not_closing (scan4 tail) (by change [(80:Byte),82,73,78,84]≠[BitVec.ofNat 8 41];decide))
  have printRead := ReadCost.token (scan3 tail) (ReadObjectCost.opening printList)
  have secondHead := ReadCost.token (context:=context) (scan11 tail)
    (ReadObjectCost.atom (by change [(81:Byte),85,79,84,69]≠[BitVec.ofNat 8 40];decide)
      (by change [(81:Byte),85,79,84,69]≠[];decide))
  exact ⟨atomHead,_,printRead,secondHead⟩

/-- Assemble the fixed original prefix with the complete5000-leaf structural
    tree READ. Full concrete initialization and original frozen fields are
    retained; no original READ or target machine execution is a premise. -/
theorem original_read : ∃ parsed events,
    ReadCost context (InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩)
      parsed (.cell 10006) events 55057 ∧
    parsed.eval.data.next=10007 ∧ parsed.records=observedNames.records ∧
    parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧
    Shell (ParseBoundary.source parsed.eval (some [])) (.cell 10001) := by
  let tail := (PrintAliasInput.treeBytes 16 5000).map key++key (41:Byte)::key (41:Byte)::key (32:Byte)::[]
  obtain ⟨atomHead,printEvents,printRead,quoteHead⟩:=prefix_sources tail
  obtain ⟨treeOut,treePtr,treeEvents,treeRead,treePending,treeKeys,treeNext,treeRoot,treeNotClose,treeNames,treeFinish⟩:=
    OriginalReadTree.read_tree_from_space_complete context 16 5000 (by decide) (by decide)
      (s11 tail) (41:Byte) [key (41:Byte),key (32:Byte)] (by decide) (by decide) (by change (32:Byte).toNat≤32;decide) rfl
  have root : treePtr=.cell 10001 := treeRoot
  rw [root] at treeRead
  have next : treeOut.eval.data.next=10002 := treeNext
  let closedTree : TokenScanResult := ⟨[BitVec.ofNat 8 41],41,key 41,[key 32],1⟩
  let closedQuote := scanState context treeOut closedTree
  have closingQuote : scanToken treeOut.pending [] treeOut.eval.world.keys=some closedTree := by
    rw [treePending,treeKeys]
    exact OriginalReadWords.scan_punctuation (41:Byte) (key (41:Byte)) [key (32:Byte)] (by decide) (by decide)
  have quoteNil := ReadListCost.nil (context:=context) closingQuote rfl
  have quoteTail := OriginalReadCompose.list_cons_from_read context treeRead quoteNil treeNotClose
  have quoteList := OriginalReadCompose.list_cons_from_read context quoteHead quoteTail
    (not_closing (scan11 tail) (by change [(81:Byte),85,79,84,69]≠[BitVec.ofNat 8 41];decide))
  have quoteRead := ReadCost.token (scan10 tail) (ReadObjectCost.opening quoteList)
  let quoteOut := allocState (allocState closedQuote (.cell 10001) (.atom 0)) (.atom 12) (.cell 10002)
  let quoteEvents := scanEvents context (s9 tail) (r10 tail)++
    (scanEvents context (s10 tail) (r11 tail)++(treeEvents++scanEvents context treeOut closedTree))
  have quoted : ReadCost context (s9 tail) quoteOut (.cell 10003) quoteEvents 55007 := by
    simpa only [closedTree,closedQuote,quoteOut,quoteEvents,scanState,allocState,AssemblyLisp.alloc,Lisp.alloc,next,r10,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] using quoteRead
  let closedAtom : TokenScanResult := ⟨[BitVec.ofNat 8 41],32,key 32,[],1⟩
  have closingAtom : scanToken quoteOut.pending [] quoteOut.eval.world.keys=some closedAtom := by
    change scanToken (41:Byte) [] [key (32:Byte)]=_
    exact OriginalReadWords.scan_punctuation (41:Byte) (key (32:Byte)) [] (by decide) (by decide)
  have atomNil := ReadListCost.nil (context:=context) closingAtom rfl
  have atomSecond := OriginalReadCompose.list_cons_from_read context quoted atomNil
    (not_closing (scan10 tail) (by change [(40:Byte)]≠[BitVec.ofNat 8 41];decide))
  have atomFirst := OriginalReadCompose.list_cons_from_read context printRead atomSecond
    (not_closing (scan3 tail) (by change [(40:Byte)]≠[BitVec.ofNat 8 41];decide))
  have atomList := OriginalReadCompose.list_cons_from_read context atomHead atomFirst
    (not_closing (scan2 tail) (by change [(65:Byte),84,79,77]≠[BitVec.ofNat 8 41];decide))
  have whole := ReadCost.token (scan1 tail) (ReadObjectCost.opening atomList)
  let parsed := allocState (allocState (allocState (scanState context quoteOut closedAtom)
    (.cell 10003) (.atom 0)) (.cell 3) (.cell 10004)) (.atom 50) (.cell 10005)
  have startEq : start tail=InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩ := by
    unfold start PrintAliasInput.inputKeys PrintAliasInput.inputBytes
    rw [List.map_append,List.map_append]
    rfl
  let fullEvents := scanEvents context (start tail) (r1 tail)++
    (scanEvents context (s1 tail) (r2 tail)++(printEvents++
      (quoteEvents++scanEvents context quoteOut closedAtom)))
  have fullSource : ReadCost context (InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩)
      parsed (.cell 10006) fullEvents 55057 := by
    rw [←startEq]
    simpa only [fullEvents,parsed,closedAtom,quoteOut,closedTree,closedQuote,scanState,allocState,
      AssemblyLisp.alloc,Lisp.alloc,next,r1,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] using whole
  have parsedNext : parsed.eval.data.next=10007 := by
    change treeOut.eval.data.next+1+1+1+1+1=10007
    omega
  have initialValid : Lisp.Valid (InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩).eval.data := by
    refine ⟨?_,?_,?_⟩
    · intro address p q found
      change none=some (p,q) at found
      cases found
    · intro address bound
      change address<0 at bound
      omega
    · intro address bound
      rfl
  have parsedValid := (read_heap_invariant (read_cost_erases context fullSource) initialValid).1
  have treeFrame := read_heap_frame (read_cost_erases context treeRead)
  have prefixHeap : (s11 tail).eval.data.heap=
      write (write (write (write (fun _=>none) 0 (.atom 47,.atom 0)) 1 (.atom 12,.cell 0))
        2 (.cell 1,.atom 0)) 3 (.atom 28,.cell 2) := rfl
  have old0 : treeOut.eval.data.heap 0=some (.atom 47,.atom 0) := by
    rw [treeFrame.2.1 0 (by change 0<4;decide),prefixHeap]
    simp [write]
  have old1 : treeOut.eval.data.heap 1=some (.atom 12,.cell 0) := by
    rw [treeFrame.2.1 1 (by change 1<4;decide),prefixHeap]
    simp [write]
  have old2 : treeOut.eval.data.heap 2=some (.cell 1,.atom 0) := by
    rw [treeFrame.2.1 2 (by change 2<4;decide),prefixHeap]
    simp [write]
  have old3 : treeOut.eval.data.heap 3=some (.atom 28,.cell 2) := by
    rw [treeFrame.2.1 3 (by change 3<4;decide),prefixHeap]
    simp [write]
  have parsedHeap : parsed.eval.data.heap=
      write (write (write (write (write treeOut.eval.data.heap 10002 (.cell 10001,.atom 0))
        10003 (.atom 12,.cell 10002)) 10004 (.cell 10003,.atom 0))
          10005 (.cell 3,.cell 10004)) 10006 (.atom 50,.cell 10005) := by
    simp only [parsed,closedAtom,quoteOut,closedQuote,closedTree,scanState,allocState,
      AssemblyLisp.alloc,Lisp.alloc,next,Nat.reduceAdd]
  have shell : Shell (ParseBoundary.source parsed.eval (some [])) (.cell 10001) := by
    constructor
    · simp only [ParseBoundary.source]
      rw [parsedHeap]
      simp [write,old0]
    · simp only [ParseBoundary.source]
      rw [parsedHeap]
      simp [write,old1]
    · simp only [ParseBoundary.source]
      rw [parsedHeap]
      simp [write,old2]
    · simp only [ParseBoundary.source]
      rw [parsedHeap]
      simp [write,old3]
    · simp only [ParseBoundary.source,parsedNext,Nat.reduceSub]
      rw [parsedHeap]
      simp [write]
    · simp only [ParseBoundary.source,parsedNext,Nat.reduceSub]
      rw [parsedHeap]
      simp [write]
    · simp only [ParseBoundary.source,parsedNext,Nat.reduceSub]
      rw [parsedHeap]
      simp [write]
    · simp only [ParseBoundary.source,parsedNext,Nat.reduceSub]
      rw [parsedHeap]
      simp [write]
    · simp only [ParseBoundary.source,parsedNext,Nat.reduceSub]
      rw [parsedHeap]
      simp [write]
    · exact parsedValid.fresh
    · change 9088<parsed.eval.data.next
      rw [parsedNext]
      decide
  refine ⟨parsed,fullEvents,fullSource,parsedNext,?_,?_,rfl,shell⟩
  · change treeOut.records=observedNames.records
    exact treeNames
  · change treeOut.finish=480
    exact treeFinish

/-- The complete ORIGINAL initialized READ of the actual input reaches the
    parse boundary and an ORIGINAL evaluator branch returning NIL, cost20 and
    exactly two teletype events. The actual WASM T result remains separate
    completed evidence; no formal machine run is assumed here. -/
theorem original_read_then_nil : ∃ parsed readEvents out events,
    ReadCost context (InitialSource.reader ⟨PrintAliasInput.inputKeys,[]⟩)
      parsed (.cell 10006) readEvents 55057 ∧
    AssemblyLisp.Eval (originalPrimitiveEffects RecordConcrete.carriedMetadata)
      (ParseBoundary.source parsed.eval (some [])) (.cell 10006) (.atom 0) out (.atom 0) events ∧
    NamedEvalCost RecordConcrete.carriedMetadata (ParseBoundary.source parsed.eval (some []))
      (.cell 10006) (.atom 0) out (.atom 0) events 20 observedNames observedNames ∧ events.length=2 := by
  obtain ⟨parsed,readEvents,read,count,records,finish,keys,shell⟩:=original_read
  obtain ⟨out,events,eval,named,length⟩:=original_atom_print_alias_erases (metadata:=RecordConcrete.carriedMetadata)
    (ParseBoundary.source parsed.eval (some [])) observedNames (.cell 10001)
      shell observed_eq_spelling (by trivial)
  refine ⟨parsed,readEvents,out,events,read,?_,?_,length⟩
  · simpa only [ParseBoundary.source,count,show 10007-1=10006 from rfl] using eval
  · simpa only [ParseBoundary.source,count,show 10007-1=10006 from rfl] using named

end SectorLisp.WasmBridge.PrintAliasReadAssembly
#print axioms SectorLisp.WasmBridge.PrintAliasReadAssembly.original_read

#print axioms SectorLisp.WasmBridge.PrintAliasReadAssembly.original_read_then_nil
