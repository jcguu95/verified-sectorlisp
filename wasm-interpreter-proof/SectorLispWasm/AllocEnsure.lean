import SectorLispWasm.AllocArithmetic
import SectorLispWasm.EnsureResult

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def allocEnsureFragment : List AdministrativeInstruction := toEList (AllocBody.body.drop 15 |>.take 4)
def allocEnd (next : Nat) : I32 := BitVec.ofNat 32 (cellAddress next+8)

theorem alloc_ensure_fragment_exact : allocEnsureFragment =
    [.basic (.getLocal 3),const32 8,.basic (.binop .i32 (.i .add)),.basic (.call 7)] := by decide +kernel

theorem allocEnd_toNat (next : Nat) (bound : cellAddress next+8 < 4294967296) :
    (allocEnd next).toNat = cellAddress next+8 := Nat.mod_eq_of_lt bound

/-- Execute the actual end-address arithmetic and complete ensure call. -/
theorem alloc_ensure_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (next old ensureAddress requireAddress : Nat)
    (addressLocal : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (cellAddress next))))
    (ensureBinding : f.inst.funcs[7]? = some ensureAddress)
    (ensureClosure : s.funcs[ensureAddress]? = some
      (.funcNative f.inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32) (oldFits : old < 65536)
    (endBound : cellAddress next+8+65535 < 4294967296)
    (capacity : max old (ceilingPages (cellAddress next+8)) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max old (ceilingPages (cellAddress next+8)) ≤ ·) = true)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,allocEnsureFragment) (ensureStore s m (allocEnd next),f,[]) := by
  let aw := BitVec.ofNat 32 (cellAddress next)
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let call : AdministrativeInstruction := .basic (.call 7)
  have h1 : ReduceTuple (s,f,allocEnsureFragment) (s,f,[const32 aw,const32 8,add,call]) := by
    rw [alloc_ensure_fragment_exact]
    simpa only [ReduceTuple,aw,add,call,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal addressLocal) [const32 8,add,call]
  have endWord : aw+8 = allocEnd next := by
    change BitVec.ofNat 32 (cellAddress next)+BitVec.ofNat 32 8 = _
    rw [← BitVec.ofNat_add]; rfl
  have h2 : ReduceTuple (s,f,[const32 aw,const32 8,add,call])
      (s,f,[const32 (allocEnd next),call]) := by
    simpa only [ReduceTuple,add,endWord,List.cons_append,List.nil_append] using
      reduce_append (add_step s f aw 8) [call]
  have n := allocEnd_toNat next (by omega)
  have ensure := ensure_call_execution s f f.inst m (allocEnd next) old ensureAddress requireAddress
    ensureBinding ensureClosure memoryBinding memoryLookup wholePages address oldFits
    (by rw [n]; exact endBound) (by rw [n]; exact capacity) (by rw [n]; exact maximum)
    requireBinding requireClosure
  have arithmetic : ReduceTrans (s,f,allocEnsureFragment) (s,f,[const32 (allocEnd next),call]) :=
    .tail (.tail .refl h1) h2
  exact arithmetic.trans ensure

/-- The proved ensure result supplies the allocation suffix's memory bound. -/
theorem alloc_ensure_memory (m : Memory) (next old : Nat) (heap : Heap)
    (wholePages : lengthMem m = old*pageSize)
    (bound : cellAddress next+8 < 4294967296)
    (stored : HeapStored heap next (memoryView m.data)) :
    cellAddress next+8 ≤ lengthMem (ensuredMemory m (allocEnd next)) ∧
    HeapStored heap next (memoryView (ensuredMemory m (allocEnd next)).data) := by
  refine ⟨?_,heapStored_ensuredMemory stored (allocEnd next)⟩
  simpa only [allocEnd_toNat next bound] using ensuredMemory_covers m (allocEnd next) old wholePages

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_ensure_fragment_exact
#print axioms SectorLisp.WasmBridge.allocEnd_toNat
#print axioms SectorLisp.WasmBridge.alloc_ensure_execution
#print axioms SectorLisp.WasmBridge.alloc_ensure_memory
