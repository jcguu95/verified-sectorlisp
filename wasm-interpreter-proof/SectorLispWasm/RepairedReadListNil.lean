import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadScanner
import SectorLispWasm.CopyAtom
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- The actual close-token suffix: concrete length/scratch comparison, hit30, and
return through both real labels. This helper assumes no future helper execution. -/
theorem read_list_nil_suffix (env : ReadRuntime) (b : HostBindings) (s : StoreRecord) (caller f : Frame)
    (m : Memory) (w : HostWorld) (count fuel finish scratch : Nat) (steps cache pending : I32)
    (state : ReadRuntimeState env count fuel finish steps cache pending (BitVec.ofNat 32 scratch) s m)
    (capacity : 65536≤lengthMem m) (instanceEq : f.inst=env.inst)
    (saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 1)))
    (stored : TokenStored m scratch [BitVec.ofNat 8 41]) (address : scratch+1<4294967296) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (ReadBody.listCheck++ReadBody.listCons))]],w⟩
      ⟨s,caller,[const32 0],hitWorld w 30⟩ := by
  let context:=state.internContext capacity
  have selected:=read_token_selection_refines s f m scratch [BitVec.ofNat 8 41] (BitVec.ofNat 8 41)
    context.scratchGlobal saved (by rw [instanceEq]; exact env.scratchBinding) context.scratchLookup context.scratchValue
    (by rw [instanceEq]; exact env.memoryBinding) context.memoryLookup stored (by simp)
    (by simp) (by omega) ReadBody.listNil []
  have check : ReduceTrans (s,f,toEList ReadBody.listCheck)
      (s,f,[.basic (.block (.result none) ReadBody.listNil)]) := by
    simpa only [ReadBody.listCheck,ite_true,extendedByte,BitVec.toNat_ofNat,BitVec.ofNat_eq_ofNat,show 41%2^8=41 from rfl] using selected
  have selection : ReduceTrans (s,f,toEList (ReadBody.listCheck++ReadBody.listCons))
      (s,f,[.basic (.block (.result none) ReadBody.listNil)]++toEList ReadBody.listCons) := by
    simpa only [toEList,List.map_append] using reduceTrans_append check (toEList ReadBody.listCons)
  obtain ⟨prefixActions,prefixRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_native_context selection caller 1) b w
  let rest:=toEList ReadBody.listCons
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) ReadBody.listNil)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList ReadBody.listNil)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 30
    (by rw [instanceEq]; exact env.hitBinding) (by rw [state.funcs]; exact env.hitClosure)
  have body : BrowserRun b hitActions ⟨s,f,toEList ReadBody.listNil,w⟩
      ⟨s,f,[const32 0,.basic .return_],hitWorld w 30⟩ := by
    simpa only [ReadBody.listNil,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32,
      appendBrowserConfig,hitWorld] using browser_run_append hit [const32 0,.basic .return_]
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have path:=BrowserRun.tail (browser_run_trans (BrowserRun.tail prefixRun (.internal enter)) wrapped)
    (.internal (copy_atom_return s caller f 0 rest))
  exact ⟨_,path⟩

theorem read_list_nil_correct (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (source : X86.scanToken st.pending [] st.eval.world.keys=some result)
    (closing : result.token=[BitVec.ofNat 8 41])
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ReaderMemory env st dynamic m) (scanMemory : ScanMemory bounds m)
    (scratchCapacity : bounds.scratch≤lengthMem m)
    (budget : st.eval.world.keys.length≤bounds.maxToken) (enough : st.eval.world.keys.length+1≤fuel)
    (instanceEq : caller.inst=env.inst) (input : ScanInput w st.eval.world.keys)
    (valid : ∀ key∈st.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+(st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288)
    (frontier : st.finish≤bounds.scratch) (table : 32768+4*env.builtins.length≤bounds.scratch)
    (heapBelow : ∀ index, index<st.eval.data.next → SlispCompiler.Wasm.cellAddress index+8≤bounds.scratch) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[.basic (.call 30)],w⟩
        ⟨s',caller,[const32 0],w'⟩ ∧
      ReadRuntimeState env (AssemblyReader.scanState browserReaderContext st result).eval.data.next
        (fuel-1-result.consumed) (AssemblyReader.scanState browserReaderContext st result).finish
        (steps+1+BitVec.ofNat 32 result.consumed)
        (BitVec.ofNat 32 (AssemblyReader.scanState browserReaderContext st result).eval.cache.toNat)
        (extendedByte (AssemblyReader.scanState browserReaderContext st result).pending)
        (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      ReaderMemory env (AssemblyReader.scanState browserReaderContext st result) dynamic m' ∧
      ScanMemory bounds m' ∧ TokenStored m' bounds.scratch result.token ∧ NoNul result.token ∧
      ScanInput w' (AssemblyReader.scanState browserReaderContext st result).eval.world.keys ∧
      w'.position=w.position+result.consumed ∧
      w'.output=w.output++(AssemblyReader.scanRequests browserReaderContext st result).map (fun r=>extendedByte r.character) ∧
      w'.events=w.events++(AssemblyReader.scanEvents browserReaderContext st result).map projectedReaderEvent ∧
      w'.mutations=w.mutations ∧ lengthMem m≤lengthMem m' ∧ ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  have positive : 0<fuel := by omega
  let f:=readListFrame env
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  obtain ⟨entry,state1⟩:=state.listEntry positive caller instanceEq
  obtain ⟨scanActions,s',m',w',scan,state',memory',scanMemory',stored,nonzero,input',position,output,events,mutations,growth,globalsFrame,bytesFrame⟩:=
    read_scan_refines env bounds b st result source s1 f m w (fuel-1) (steps+1) dynamic state1 memory scanMemory
      scratchCapacity budget (by omega) rfl input valid noMutations outRoom eventRoom frontier table heapBelow
  let f1:=setLocalFrame f 0 (.int32 (BitVec.ofNat 32 result.token.length))
  let rest:=toEList (ReadBody.listCheck++ReadBody.listCons)
  have set : ReduceTuple (s',f,[const32 (BitVec.ofNat 32 result.token.length),.basic (.setLocal 0)]++rest)
      (s',f1,rest) := by
    simpa only [ReduceTuple,List.nil_append,f1,const32] using reduce_append
      (Reduce.setLocal (s:=s') (f:=f) (i:=0) (v:=.int32 (BitVec.ofNat 32 result.token.length))
        (f':=f1) rfl (by simp [f,readListFrame]) rfl) rest
  have scanBody : BrowserRun b scanActions
      ⟨s1,f,toEList (ReadBody.listScan++ReadBody.listCheck++ReadBody.listCons),w⟩
      ⟨s',f,[const32 (BitVec.ofNat 32 result.token.length),.basic (.setLocal 0)]++rest,w'⟩ := by
    have appended:=browser_run_append scan ([.basic (.setLocal 0)]++rest)
    change BrowserRun b scanActions
      ⟨s1,f,[const32 0,.basic (.call 26)]++([.basic (.setLocal 0)]++rest),w⟩
      ⟨s',f,[const32 (BitVec.ofNat 32 result.token.length)]++([.basic (.setLocal 0)]++rest),w'⟩ at appended
    rw [←List.append_assoc,←List.append_assoc] at appended
    exact appended
  have prepared:=BrowserRun.tail scanBody (.internal set)
  have nested:=browser_run_native (browser_run_label prepared 1 []) caller 1
  have saved : f1.locs[0]?=some (.int32 (BitVec.ofNat 32 1)) := by
    simpa only [f1,setLocalFrame,closing,List.length_cons,List.length_nil] using
      List.getElem?_set_self (l:=f.locs) (i:=0) (a:=.int32 (BitVec.ofNat 32 result.token.length))
        (by simp [f,readListFrame])
  have token : TokenStored m' bounds.scratch [BitVec.ofNat 8 41] := by rw [←closing]; exact stored
  obtain ⟨suffixActions,suffix⟩:=read_list_nil_suffix env b s' caller f1 m' w'
    st.eval.data.next (fuel-1-result.consumed) st.finish bounds.scratch
    (steps+1+BitVec.ofNat 32 result.consumed) (BitVec.ofNat 32 result.cache.word.toNat) (extendedByte result.pending)
    state' memory'.memory.atomMemory rfl saved token (by have h:=bounds.addressBound; omega)
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  have full:=browser_run_trans entryRun (browser_run_trans nested suffix)
  refine ⟨entryActions++((scanActions++[.internal])++suffixActions),s',m',hitWorld w' 30,?_,state',memory',
    scanMemory',stored,nonzero,?_,?_,?_,?_,?_,growth,(reader_tick_frame env s fuel steps).trans (ReaderStoreFrame.ofScan globalsFrame),bytesFrame⟩
  · simpa only [f,s1,rest] using full
  · exact input'.hit 30
  · simpa only [hitWorld] using position
  · simpa only [hitWorld] using output
  · simpa only [hitWorld] using events
  · simpa only [hitWorld] using mutations

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_list_nil_suffix

#print axioms SectorLisp.WasmBridge.RepairedReader.read_list_nil_correct
