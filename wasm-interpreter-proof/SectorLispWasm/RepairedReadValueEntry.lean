import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadMutualCorrect
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- A global assignment of its present value leaves the actual store unchanged. -/
theorem reader_global_write_self (s : StoreRecord) (index : Nat) (g : Global)
    (found : s.globals[index]?=some g) : writeGlobal s index g g.val=s := by
  obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp found
  have unchanged : s.globals.set index g=s.globals := by
    rw [←value]; exact List.set_getElem_self bound
  simp only [writeGlobal,unchanged]

/-- The actual cache mask is exactly the low source byte, not CR-normalized lookahead. -/
theorem reader_cache_low_byte (cache : X86.Word) :
    (BitVec.ofNat 32 cache.toNat &&& (255 : I32))=extendedByte (BitVec.ofNat 8 cache.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_ofNat,extendedByte]
  have bound:=cache.isLt
  change (cache.toNat%4294967296 &&& 255)=(cache.toNat%256)%4294967296
  rw [Nat.mod_eq_of_lt (by omega)]
  change cache.toNat &&& (2^8-1)=(cache.toNat%256)%4294967296
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

def readValueFrame (env : ReadRuntime) : Frame := {inst:=env.inst,locs:=[]}

/-- Full native read_value31 invocation and actual low-cache-byte pending assignment.
The explicit source-entry compatibility makes this assignment retain the represented state.
Without compatibility, read_value31 does not preserve arbitrary source pending. -/
theorem read_value_entry (env : ReadRuntime) (st : AssemblyReader.ReaderState)
    (s : StoreRecord) (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (scratch : Nat)
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (compatible : st.pending=BitVec.ofNat 8 st.eval.cache.toNat) (instanceEq : caller.inst=env.inst) :
    ReduceTrans (s,caller,[.basic (.call 31)])
      (s,caller,[.local 1 (readValueFrame env) [.label 1 [] (toEList [.const (.int32 0),.call 26,.call 29])]]) := by
  let f:=readValueFrame env
  have call : ReduceTuple (s,caller,[.basic (.call 31)]) (s,caller,[.invoke env.valueAddress]) :=
    Reduce.call (by rw [instanceEq]; exact env.valueBinding)
  have invoke : ReduceTuple (s,caller,[.invoke env.valueAddress])
      (s,caller,[.local 1 f [.label 1 [] (toEList ReadBody.valueBody)]]) := by
    exact Reduce.invokeNative (.funcNative env.inst (.tf [] [.i32]) [] ReadBody.valueBody)
      [] [] [] 0 0 [] env.inst (by rw [state.funcs]; exact env.valueClosure)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let gCache : Global:={env.cacheTemplate with val:=.int32 (BitVec.ofNat 32 st.eval.cache.toNat)}
  let gPending : Global:={env.pendingTemplate with val:=.int32 (extendedByte st.pending)}
  have read : ReduceTuple (s,f,toEList ReadBody.valueEntry)
      (s,f,[const32 (BitVec.ofNat 32 st.eval.cache.toNat),const32 255,
        .basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)]) := by
    simpa only [ReduceTuple,ReadBody.valueEntry,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32,gCache] using
      reduce_append (global_read_step s f 7 7 gCache (by change env.inst.globs[7]?=some 7; rw [env.cacheBinding]; exact congrArg some env.cacheIndex)
        state.cacheLookup) [const32 255,.basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)]
  have arithmetic : appBinop (.i .and) (.int32 (BitVec.ofNat 32 st.eval.cache.toNat)) (.int32 255)=
      some (.int32 (extendedByte st.pending)) := by
    change some (Wasm.Value.int32 (BitVec.ofNat 32 st.eval.cache.toNat &&& (255:I32)))=some (Wasm.Value.int32 (extendedByte st.pending))
    rw [reader_cache_low_byte,compatible]
  have mask : ReduceTuple
      (s,f,[const32 (BitVec.ofNat 32 st.eval.cache.toNat),const32 255,
        .basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)])
      (s,f,[const32 (extendedByte st.pending),.basic (.setGlobal 8)]) :=
    reduce_append (.simple (ReduceSimple.binopSuccess rfl rfl rfl arithmetic)) [.basic (.setGlobal 8)]
  have put : ReduceTuple (s,f,[const32 (extendedByte st.pending),.basic (.setGlobal 8)]) (s,f,[]) := by
    have write:=global_write_step s f 8 8 gPending (.int32 (extendedByte st.pending)) env.pendingBinding state.pendingLookup
    have self : writeGlobal s 8 gPending (.int32 (extendedByte st.pending))=s :=
      reader_global_write_self s 8 gPending state.pendingLookup
    rw [self] at write; exact write
  have reset : ReduceTrans (s,f,toEList ReadBody.valueEntry) (s,f,[]) := .tail (.tail (.tail .refl read) mask) put
  have body : ReduceTrans (s,f,toEList ReadBody.valueBody)
      (s,f,toEList [.const (.int32 0),.call 26,.call 29]) := by
    simpa only [ReadBody.valueBody,toEList,List.map_append,List.nil_append] using
      reduceTrans_append reset (toEList [.const (.int32 0),.call 26,.call 29])
  have entered : ReduceTrans (s,caller,[.basic (.call 31)])
      (s,caller,[.local 1 f [.label 1 [] (toEList ReadBody.valueBody)]]) := .tail (.tail .refl call) invoke
  exact entered.trans (reduceTrans_native_context body caller 1)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.reader_global_write_self
#print axioms SectorLisp.WasmBridge.RepairedReader.reader_cache_low_byte
#print axioms SectorLisp.WasmBridge.RepairedReader.read_value_entry
