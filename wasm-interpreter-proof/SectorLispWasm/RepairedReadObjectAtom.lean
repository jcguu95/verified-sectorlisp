import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadEntry
import SectorLispWasm.RepairedReadMemory
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def readObjectAtomStore (env : ReadRuntime) (s : StoreRecord) (m : Memory) (fuel finish : Nat)
    (steps cache : I32) (token : List X86.Byte) (dynamic : List (Nat × List X86.Byte)) : StoreRecord :=
  internResultStore (scanTickStore env.toScanRuntime s fuel steps) m token (InitialBuiltins.originalRecords++dynamic) finish
    {env.cacheTemplate with val := .int32 cache}
    {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)}

/-- Complete actual object29 atomic branch: native entry/tick, real delimiter test, hit28,
full intern28 and original caller return. No child execution or correctness premise is assumed. -/
theorem read_object_atom_correct (env : ReadRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (count fuel finish scratch : Nat) (steps cache pending : I32)
    (token : List X86.Byte) (dynamic : List (Nat × List X86.Byte)) (heap : SectorLisp.Heap)
    (state : ReadRuntimeState env count fuel finish steps cache pending (BitVec.ofNat 32 scratch) s m)
    (memory : ReadMemory env heap count finish dynamic m)
    (stored : TokenStored m scratch token) (nonzero : NoNul token) (nonempty : token≠[])
    (opening : token≠[BitVec.ofNat 8 40]) (tokenBound : token.length<32768)
    (sourceFits : scratch+token.length<4294967296) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (newRoom : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none →
      finish+token.length+1≤env.atomLimit ∧ finish+token.length+1≤32768 ∧ finish+token.length+1≤scratch) :
    ∃ actions dynamicResult,
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 29)],w⟩
        ⟨readObjectAtomStore env s m fuel finish steps cache token dynamic,caller,
          [const32 (runtimeWord (.atom (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).symbol))],
          internResultWorld (hitWorld w 28) token (InitialBuiltins.originalRecords++dynamic)⟩ ∧
      ReadRuntimeState env count (fuel-1) (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).finish (steps+1)
        (BitVec.ofNat 32 token.length+1) pending (BitVec.ofNat 32 scratch)
        (readObjectAtomStore env s m fuel finish steps cache token dynamic)
        (internResultMemory m token (InitialBuiltins.originalRecords++dynamic) finish) ∧
      (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).records=InitialBuiltins.originalRecords++dynamicResult ∧
      ReadMemory env heap count (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).finish dynamicResult
        (internResultMemory m token (InitialBuiltins.originalRecords++dynamic) finish) := by
  let f := readObjectFrame env (BitVec.ofNat 32 token.length)
  let s1 := scanTickStore env.toScanRuntime s fuel steps
  obtain ⟨entry,state1⟩ := state.objectEntry positive caller instanceEq (BitVec.ofNat 32 token.length)
  have context := state1.internContext memory.atomMemory
  have saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 token.length)) := rfl
  have selected := read_token_selection_refines s1 f m scratch token (BitVec.ofNat 8 40) context.scratchGlobal
    saved env.scratchBinding context.scratchLookup context.scratchValue env.memoryBinding context.memoryLookup
    stored nonempty (by omega) (by omega) ReadBody.objectList []
  have check : ReduceTrans (s1,f,toEList ReadBody.objectCheck)
      (s1,f,[.basic (.block (.result none) [])]) := by
    simpa only [ReadBody.objectCheck,opening,ite_false,extendedByte,BitVec.toNat_ofNat,BitVec.ofNat_eq_ofNat] using selected
  have empty := void_block_execution (.refl : ReduceTrans (s1,f,toEList []) (s1,f,[]))
  have prefixRun : ReduceTrans (s1,f,toEList (ReadBody.objectCheck++ReadBody.objectAtom))
      (s1,f,toEList ReadBody.objectAtom) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
      reduceTrans_append (check.trans empty) (toEList ReadBody.objectAtom)
  obtain ⟨prefixActions,prefixBrowser,_⟩ := browser_run_of_reduceTrans prefixRun b w
  obtain ⟨hitActions,hit⟩ := browser_hit_call b s1 f w env.hitAddress 28 env.hitBinding
    (by rw [state1.funcs]; exact env.hitClosure)
  have lengthRead : ReduceTuple (s1,f,[.basic (.getLocal 0),.basic (.call 28)])
      (s1,f,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 28)]
  obtain ⟨readActions,readRun,_⟩ := browser_run_of_reduceTrans (.tail .refl lengthRead : ReduceTrans _ _) b (hitWorld w 28)
  obtain ⟨internActions,internRun⟩ := RepairedIntern.original_correct b s1 f env.inst m (hitWorld w 28) scratch finish token
    dynamic env.internAddress {env.cacheTemplate with val := .int32 cache}
    {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)} context rfl
    env.internBinding (by rw [state1.funcs]; exact env.internClosure)
    (by simpa only [env.cacheIndex] using env.cacheBinding) state1.cacheLookup
    env.frontierBinding state1.frontierLookup rfl state1.finishBound (by simpa only [env.builtinExact] using memory.builtinNames)
    memory.dynamicNames stored nonzero tokenBound sourceFits env.atomLimit
    {env.atomTemplate with val := .int32 (BitVec.ofNat 32 env.atomLimit)} env.requireAddress
    env.atomBinding state1.atomLookup rfl env.atomLimitFits env.requireBinding
    (by rw [state1.funcs]; exact env.requireClosure) newRoom
  have suffixRun := browser_run_trans
    (browser_run_append hit [.basic (.getLocal 0),.basic (.call 28)]) (browser_run_trans readRun internRun)
  have body : BrowserRun b (prefixActions++(hitActions++(readActions++internActions)))
      ⟨s1,f,toEList (ReadBody.objectCheck++ReadBody.objectAtom),w⟩
      ⟨readObjectAtomStore env s m fuel finish steps cache token dynamic,f,
        [const32 (BitVec.ofNat 32 (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).symbol)],
        internResultWorld (hitWorld w 28) token (InitialBuiltins.originalRecords++dynamic)⟩ := by
    simpa only [ReadBody.objectAtom,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,readObjectAtomStore,s1] using browser_run_trans prefixBrowser suffixRun
  obtain ⟨entryActions,entryRun,_⟩ := browser_run_of_reduceTrans entry b w
  have returned := browser_native_return b s1 _ caller f f w _ _ _ _ body
  have run := browser_run_trans entryRun returned
  obtain ⟨dynamicResult,records,memoryResult⟩ := memory.afterIntern token nonzero (fun miss => (newRoom miss).2.1)
  refine ⟨entryActions++((prefixActions++(hitActions++(readActions++internActions)))++[.internal,.internal]),
    dynamicResult,?_,?_,records,memoryResult⟩
  · simpa only [f,s1,runtimeWord,SlispCompiler.pointerWord] using run
  · simpa only [readObjectAtomStore,s1] using state1.afterIntern token (InitialBuiltins.originalRecords++dynamic)
      (fun miss => (newRoom miss).2.1)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_object_atom_correct
