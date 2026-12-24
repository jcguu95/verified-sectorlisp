import SectorLispWasm.InternBody
import SectorLispWasm.EqTokenSpelling

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Concrete name-comparison and hit closures plus finite memory; no execution is assumed. -/
structure InternContext (s : StoreRecord) (inst : Instance) (m : Memory) (scratch : Nat) where
  eqAddress : Nat
  hitAddress : Nat
  scratchGlobal : Global
  eqBinding : inst.funcs[27]? = some eqAddress
  eqClosure : s.funcs[eqAddress]? = some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body)
  hitBinding : inst.funcs[3]? = some hitAddress
  hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))
  scratchBinding : inst.globs[9]? = some 9
  scratchLookup : s.globals[9]? = some scratchGlobal
  scratchValue : scratchGlobal.val = .int32 (BitVec.ofNat 32 scratch)
  memoryBinding : inst.memory[0]? = some 0
  memoryLookup : s.mems[0]? = some m
  atomMemory : 65536 ≤ lengthMem m

/-- Actual intern cache assignment computes length+1 and changes only that global. -/
theorem intern_cache_execution (s : StoreRecord) (f : Frame) (length : I32) (g : Global)
    (saved : f.locs[0]? = some (.int32 length)) (binding : f.inst.globs[7]? = some 7)
    (found : s.globals[7]? = some g) :
    ReduceTrans (s,f,toEList InternBody.cache) (writeGlobal s 7 g (.int32 (length+1)),f,[]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setGlobal 7)
  have h1 : ReduceTuple (s,f,toEList InternBody.cache) (s,f,[const32 length,const32 1,add,put]) :=
    reduce_append (Reduce.getLocal saved) [const32 1,add,put]
  have h2 : ReduceTuple (s,f,[const32 length,const32 1,add,put]) (s,f,[const32 (length+1),put]) :=
    reduce_append (add_step s f length 1) [put]
  have h3 : ReduceTuple (s,f,[const32 (length+1),put]) (writeGlobal s 7 g (.int32 (length+1)),f,[]) :=
    global_write_step s f 7 7 g (.int32 (length+1)) binding found
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- The cache write retains all concrete helper and memory bindings. -/
def InternContext.afterCache {s : StoreRecord} {inst : Instance} {m : Memory} {scratch : Nat}
    (context : InternContext s inst m scratch) (g : Global) (length : I32) :
    InternContext (writeGlobal s 7 g (.int32 (length+1))) inst m scratch := by
  refine {context with scratchLookup := ?_}
  rw [global_write_other _ 7 9 _ _ (by decide)]
  exact context.scratchLookup

/-- Original address calculation and four-byte table lookup, retaining the source spelling pointer. -/
theorem intern_builtin_address (s : StoreRecord) (f : Frame) (m : Memory) (i : Nat)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 2 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (before : i < 12) (room : 65536 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList InternBody.builtinAddress)
      (s,setLocalFrame f 2 (.int32 (load32 (memoryView m.data) (32768+4*i))),[]) := by
  let iw := BitVec.ofNat 32 i
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let load : AdministrativeInstruction := .basic (.load .i32 none ⟨0,2,0⟩)
  let put : AdministrativeInstruction := .basic (.setLocal 2)
  have word : (32768 : I32)+iw*4 = BitVec.ofNat 32 (32768+4*i) := by
    change BitVec.ofNat 32 32768 + BitVec.ofNat 32 i * BitVec.ofNat 32 4 = _
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,Nat.mul_comm i 4]
  have addressNat : ((32768 : I32)+iw*4).toNat = 32768+4*i := by
    rw [word]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ReduceTuple (s,f,toEList InternBody.builtinAddress)
      (s,f,[const32 32768,const32 iw,const32 4,mul,add,load,put]) := by
    simpa only [ReduceTuple,InternBody.builtinAddress,toEList,List.map_cons,List.map_nil,const32,iw,mul,add,load,put,
      List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal saved) [const32 32768] [const32 4,mul,add,load,put] rfl
  have h2 : ReduceTuple (s,f,[const32 32768,const32 iw,const32 4,mul,add,load,put])
      (s,f,[const32 32768,const32 (iw*4),add,load,put]) :=
    reduce_context (mul_step s f iw 4) [const32 32768] [add,load,put] rfl
  have h3 : ReduceTuple (s,f,[const32 32768,const32 (iw*4),add,load,put])
      (s,f,[const32 (32768+iw*4),load,put]) := reduce_append (add_step s f 32768 (iw*4)) [load,put]
  have h4 : ReduceTuple (s,f,[const32 (32768+iw*4),load,put])
      (s,f,[const32 (load32 (memoryView m.data) (32768+4*i)),put]) := by
    simpa only [ReduceTuple,addressNat,load,List.cons_append,List.nil_append] using
      reduce_append (load_word_step s f m (32768+iw*4) binding found (by rw [addressNat]; omega)) [put]
  have h5 : ReduceTuple (s,f,[const32 (load32 (memoryView m.data) (32768+4*i)),put])
      (s,setLocalFrame f 2 (.int32 (load32 (memoryView m.data) (32768+4*i))),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5

/-- Actual arguments, complete native comparison call, and original if selection. -/
theorem intern_name_check (s : StoreRecord) (f : Frame) (m : Memory) (scratch offset : Nat)
    (name token : List X86.Byte) (context : InternContext s f.inst m scratch)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length)))
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (nameNonzero : NoNul name) (tokenNonzero : NoNul token) (nameAtom : offset+name.length < 32768)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ReduceTrans (s,f,toEList InternBody.check)
      (s,f,[.basic (.block (.result none) (if name=token then InternBody.hitReturn else []))]) := by
  let tailCode : List AdministrativeInstruction := [.basic (.call 27),.basic (.if_ (.result none) InternBody.hitReturn [])]
  have h1 : ReduceTuple (s,f,toEList InternBody.check)
      (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.getLocal 0)] ++ tailCode) := by
    change Reduce s f [.basic (.getLocal 2),.basic (.getLocal 0),.basic (.call 27),
      .basic (.if_ (.result none) InternBody.hitReturn [])]
      s f [const32 (BitVec.ofNat 32 offset),.basic (.getLocal 0),.basic (.call 27),
        .basic (.if_ (.result none) InternBody.hitReturn [])]
    exact reduce_append (Reduce.getLocal savedOffset) [.basic (.getLocal 0),.basic (.call 27),
      .basic (.if_ (.result none) InternBody.hitReturn [])]
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.getLocal 0)] ++ tailCode)
      (s,f,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 token.length)] ++ tailCode) :=
    reduce_context (Reduce.getLocal savedLength) [const32 (BitVec.ofNat 32 offset)] tailCode rfl
  have args : ReduceTrans (s,f,toEList InternBody.check)
      (s,f,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 token.length)] ++ tailCode) :=
    .tail (.tail .refl h1) h2
  have eqCall := eq_token_spelling_refines s f m f.inst offset scratch name token context.eqAddress 9 context.scratchGlobal
    rfl context.eqBinding context.eqClosure context.scratchBinding context.scratchLookup context.scratchValue
    context.memoryBinding context.memoryLookup nameStored tokenStored nameNonzero tokenNonzero nameAtom
    tokenBound tokenFits context.atomMemory
  have called : ReduceTrans (s,f,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 token.length)] ++ tailCode)
      (s,f,[const32 (wasmBool (decide (name=token))),.basic (.if_ (.result none) InternBody.hitReturn [])]) := by
    simpa only [ReduceTrans,ReduceTuple,tailCode,List.cons_append,List.nil_append] using
      reduceTrans_append eqCall [.basic (.if_ (.result none) InternBody.hitReturn [])]
  have selected := (args.trans called).tail (boolean_if_step s f (decide (name=token)) InternBody.hitReturn [])
  simpa only [ReduceTrans,ReduceTuple,decide_eq_true_eq] using selected

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_cache_execution

#print axioms SectorLisp.WasmBridge.InternContext.afterCache

#print axioms SectorLisp.WasmBridge.intern_builtin_address

#print axioms SectorLisp.WasmBridge.intern_name_check
