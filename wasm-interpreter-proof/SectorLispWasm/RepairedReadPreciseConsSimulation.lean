import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseChildResources
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete native cons source-rule composition from the uniform head/tail induction hypotheses.
All prefix, host, saved-local, allocation, memory and finite-resource duties are derived. -/
theorem read_precise_cons_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (headState tailState : AssemblyReader.ReaderState) (head tail : Ptr)
    (headEvents tailEvents : List X86.BiosEvent) (headCost tailCost : Nat)
    (parsed : X86.scanToken st.pending [] st.eval.world.keys=some result)
    (closing : result.token≠[BitVec.ofNat 8 41])
    (headBudget : ReadObjectCost browserReaderContext result.token
      (AssemblyReader.scanState browserReaderContext st result) headState head headEvents headCost)
    (tailBudget : ReadListCost browserReaderContext headState tailState tail tailEvents tailCost)
    (headChild : PreciseReadObjectSimulation env bounds b result.token
      (AssemblyReader.scanState browserReaderContext st result) headState head headEvents headCost)
    (tailChild : PreciseReadListSimulation env bounds b headState tailState tail tailEvents tailCost) :
    PreciseReadListSimulation env bounds b st (AssemblyReader.allocState tailState head tail)
      (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents browserReaderContext st result++headEvents++tailEvents)
      (2+result.consumed+headCost+tailCost) := by
  intro s caller m w fuel steps dynamic inputs
  let scanned:=AssemblyReader.scanState browserReaderContext st result
  have scanSource:=ReadSourceEffects.scan browserReaderContext st result parsed
  obtain ⟨headConsumed,headSource,headBound,headPositive⟩:=read_object_cost_observations _ headBudget
  obtain ⟨tailConsumed,tailSource,tailBound,tailPositive⟩:=read_list_cost_observations _ tailBudget
  have allocSource:=ReadSourceEffects.alloc browserReaderContext tailState head tail
  have fullSource:=((scanSource.trans headSource).trans tailSource).trans allocSource
  have normalizedSource : ReadSourceEffects browserReaderContext st (AssemblyReader.allocState tailState head tail)
      (AssemblyReader.scanEvents browserReaderContext st result++headEvents++tailEvents)
      (result.consumed+headConsumed+tailConsumed) := by
    simpa only [List.append_nil,Nat.add_zero] using fullSource
  obtain ⟨frontier,table,heapBelow⟩:=inputs.scanLayout normalizedSource
  have tokenBound : result.token.length≤bounds.maxToken := by
    have bound:=read_scan_token_bound st.pending [] st.eval.world.keys result parsed
    simp only [List.length_nil,Nat.zero_add] at bound
    exact Nat.le_trans bound inputs.queueBound
  have lengthFits : result.token.length<4294967296 := by have bound:=bounds.addressBound; omega
  have enough : result.consumed+1≤fuel := by have bound:=inputs.enough; omega
  obtain ⟨prefixActions,sScan,mScan,wScan,prefixRun,scanState,scanMemory,scanPages,stored,nonzero,
      scanInput,position,output,events,mutations,scanGrowth,prefixGlobals,prefixBytes⟩:=
    read_precise_list_cons_prefix env bounds b st result parsed closing lengthFits s caller m w fuel steps dynamic
      inputs.state inputs.representation inputs.scanMemory inputs.queueBound enough
      inputs.instanceEq inputs.input inputs.valid inputs.noMutations inputs.outputRoom inputs.eventRoom frontier table heapBelow
  have prefixFrame:=browser_run_reader_frame prefixRun
  have scanEffects : ScanEffects w wScan (st.eval.world.keys.take result.consumed) := by
    refine ⟨?_,?_,prefixFrame.1,?_,mutations⟩
    · simpa only [AssemblyReader.scanRequests] using output
    · simpa only [AssemblyReader.scanEvents] using events
    · simpa only [List.length_take,Nat.min_eq_left scanSource.bound] using position
  let f:=readScannedListFrame env (BitVec.ofNat 32 result.token.length)
  let wHeadEntry:=hitWorld wScan 31
  have scanEffectsHit : ScanEffects w wHeadEntry (st.eval.world.keys.take result.consumed) := by
    simpa only [List.append_nil] using scanEffects.trans (ScanEffects.hit wScan 31)
  have scanFuel : fuel-1-result.consumed=fuel-(1+result.consumed) := by omega
  have scanSteps : steps+1+BitVec.ofNat 32 result.consumed=steps+BitVec.ofNat 32 (1+result.consumed) := by
    rw [Nat.add_comm 1 result.consumed]; exact scan_steps_succ steps result.consumed
  have initialHeadState : ReadRuntimeState env scanned.eval.data.next (fuel-(1+result.consumed)) scanned.finish
      (steps+BitVec.ofNat 32 (1+result.consumed)) (BitVec.ofNat 32 scanned.eval.cache.toNat)
      (extendedByte scanned.pending) (BitVec.ofNat 32 bounds.scratch) sScan mScan := by
    simpa only [scanFuel,scanSteps,scanned] using scanState
  have headHeap : headState.eval.data.next≤(AssemblyReader.allocState tailState head tail).eval.data.next :=
    Nat.le_trans tailSource.heap allocSource.heap
  have headAtom : headState.finish≤(AssemblyReader.allocState tailState head tail).finish :=
    Nat.le_trans tailSource.frontier allocSource.frontier
  have headInputs:=inputs.afterPrefix scanSource scanEffectsHit initialHeadState scanMemory scanPages scanGrowth
    (childCaller:=f) (childCost:=headCost) rfl (by omega) headHeap headAtom
  obtain ⟨headActions,sHead,mHead,wHead,dynamicHead,nHead,headRun,headFinal,headMemory,headPages,
      headGrowth,headEffectsSource,headEffects,headInput,headGlobals,headBytes⟩:=
    headChild sScan f mScan wHeadEntry (fuel-(1+result.consumed))
      (steps+BitVec.ofNat 32 (1+result.consumed)) dynamic headInputs stored nonzero tokenBound
  obtain ⟨throughHeadSource,throughHeadEffects⟩:=read_effects_trans scanSource headEffectsSource scanEffectsHit headEffects
  have headFuel : fuel-(1+result.consumed)-headCost=fuel-(1+result.consumed+headCost) := by omega
  have headSteps : steps+BitVec.ofNat 32 (1+result.consumed)+BitVec.ofNat 32 headCost=
      steps+BitVec.ofNat 32 (1+result.consumed+headCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  have initialTailState : ReadRuntimeState env headState.eval.data.next
      (fuel-(1+result.consumed+headCost)) headState.finish
      (steps+BitVec.ofNat 32 (1+result.consumed+headCost)) (BitVec.ofNat 32 headState.eval.cache.toNat)
      (extendedByte headState.pending) (BitVec.ofNat 32 bounds.scratch) sHead mHead := by
    simpa only [headFuel,headSteps] using headFinal
  let fHead:=setLocalFrame f 1 (.int32 (runtimeWord head))
  have tailInputs:=inputs.afterPrefix throughHeadSource throughHeadEffects initialTailState headMemory headPages
    (Nat.le_trans scanGrowth headGrowth) (childCaller:=fHead) (childCost:=tailCost) rfl (by omega)
    allocSource.heap allocSource.frontier
  obtain ⟨tailActions,sTail,mTail,wTail,dynamicTail,nTail,tailRun,tailFinal,tailMemory,tailPages,
      tailGrowth,tailEffectsSource,tailEffects,tailInput,tailGlobals,tailBytes⟩:=
    tailChild sHead fHead mHead wHead (fuel-(1+result.consumed+headCost))
      (steps+BitVec.ofNat 32 (1+result.consumed+headCost)) dynamicHead tailInputs
  have positive : 0<fuel-(1+result.consumed+headCost)-tailCost := by have h:=inputs.enough; omega
  have room : tailState.eval.data.next<env.heapLimit := by
    have h:=inputs.heapSpace
    simp only [AssemblyReader.allocState,AssemblyLisp.alloc,Lisp.alloc] at h
    omega
  have saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 result.token.length)) := by
    simpa only [f,readScannedListFrame,setLocalFrame] using
      List.getElem?_set_self (l:=(readListFrame env).locs) (i:=0)
        (a:=.int32 (BitVec.ofNat 32 result.token.length)) (by simp [readListFrame])
  have headRun' : BrowserRun b headActions
      ⟨sScan,f,[const32 (BitVec.ofNat 32 result.token.length),.basic (.call 29)],hitWorld wScan 31⟩
      ⟨sHead,f,[const32 (runtimeWord head)],wHead⟩ := headRun
  obtain ⟨suffixActions,sFinal,mFinal,suffixRun,stateFinal,memoryFinal,pagesFinal,allocGrowth,allocGlobals,allocBytes⟩:=
    read_cons_composition env bounds b sScan sHead sTail f caller wScan wHead wTail
      (BitVec.ofNat 32 result.token.length) head tail headActions tailActions saved
      (by simp [f,readScannedListFrame,setLocalFrame,readListFrame]) rfl
      (by rw [scanState.funcs]; exact env.hitClosure) headRun' tailRun
      tailState mTail (fuel-(1+result.consumed+headCost)-tailCost)
      (steps+BitVec.ofNat 32 (1+result.consumed+headCost)+BitVec.ofNat 32 tailCost)
      dynamicTail tailFinal tailMemory tailPages positive room inputs.limits.heapLayout
  obtain ⟨throughTailSource,throughTailEffects⟩:=
    read_effects_trans throughHeadSource tailEffectsSource throughHeadEffects tailEffects
  have finalSource : ReadSourceEffects browserReaderContext st (AssemblyReader.allocState tailState head tail)
      (AssemblyReader.scanEvents browserReaderContext st result++headEvents++tailEvents)
      (result.consumed+nHead+nTail) := by
    simpa only [List.append_nil,Nat.add_zero] using throughTailSource.trans allocSource
  have finalFuel : fuel-(1+result.consumed+headCost)-tailCost-1=
      fuel-(2+result.consumed+headCost+tailCost) := by omega
  have finalSteps : steps+BitVec.ofNat 32 (1+result.consumed+headCost)+BitVec.ofNat 32 tailCost+1=
      steps+BitVec.ofNat 32 (2+result.consumed+headCost+tailCost) := by
    change steps+BitVec.ofNat 32 (1+result.consumed+headCost)+BitVec.ofNat 32 tailCost+BitVec.ofNat 32 1=_
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2; omega
  refine ⟨prefixActions++suffixActions,sFinal,mFinal,wTail,dynamicTail,result.consumed+nHead+nTail,
    ?_,?_,memoryFinal,pagesFinal,?_,finalSource,throughTailEffects,tailInput,((prefixGlobals.trans headGlobals).trans tailGlobals).trans allocGlobals,?_⟩
  · exact browser_run_trans prefixRun suffixRun
  · simpa only [finalFuel,finalSteps] using stateFinal
  · exact Nat.le_trans (Nat.le_trans (Nat.le_trans scanGrowth headGrowth) tailGrowth) allocGrowth

  · have headFrontier : st.finish≤headState.finish := headSource.frontier
    have tailFrontier : st.finish≤tailState.finish := Nat.le_trans headFrontier tailSource.frontier
    exact ((prefixBytes.trans headBytes).trans (tailBytes.restrict headFrontier)).trans (allocBytes.restrict tailFrontier)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_cons_simulation
