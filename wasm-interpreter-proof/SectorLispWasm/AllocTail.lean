import SectorLispWasm.AllocArithmetic
import SectorLispWasm.AllocRefinement
import SectorLispWasm.Globals

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def allocCountFragment : List AdministrativeInstruction := toEList (AllocBody.body.drop 25 |>.take 4)

theorem alloc_count_fragment_exact : allocCountFragment =
    [.basic (.getLocal 2),const32 1,.basic (.binop .i32 (.i .add)),.basic (.setGlobal 1)] := by
  decide +kernel

/-- Execute the concrete count increment using the saved local index. -/
theorem alloc_count_execution (s : StoreRecord) (f : Frame) (next index : Nat) (g : Global)
    (localIndex : f.locs[2]? = some (.int32 (BitVec.ofNat 32 next)))
    (binding : f.inst.globs[1]? = some index) (found : s.globals[index]? = some g) :
    ReduceTrans (s,f,allocCountFragment)
      (writeGlobal s index g (.int32 (BitVec.ofNat 32 (next+1))),f,[]) := by
  let idx := BitVec.ofNat 32 next
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setGlobal 1)
  have h1 : ReduceTuple (s,f,allocCountFragment) (s,f,[const32 idx,const32 1,add,put]) := by
    rw [alloc_count_fragment_exact]
    simpa only [ReduceTuple, const32, idx, add, put, List.cons_append, List.nil_append] using
      reduce_append (Reduce.getLocal localIndex) [const32 1,add,put]
  have inc : idx+1 = BitVec.ofNat 32 (next+1) := by
    change BitVec.ofNat 32 next + BitVec.ofNat 32 1 = _
    rw [← BitVec.ofNat_add]
  have h2 : ReduceTuple (s,f,[const32 idx,const32 1,add,put])
      (s,f,[const32 (BitVec.ofNat 32 (next+1)),put]) := by
    simpa only [ReduceTuple, add, inc, List.cons_append, List.nil_append] using
      reduce_append (add_step s f idx 1) [put]
  have h3 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (next+1)),put])
      (writeGlobal s index g (.int32 (BitVec.ofNat 32 (next+1))),f,[]) :=
    global_write_step s f 1 index g (.int32 (BitVec.ofNat 32 (next+1))) binding found
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- The entire alloc suffix after ensure: stores, count update and returned pointer. -/
def allocTail : List AdministrativeInstruction := toEList (AllocBody.body.drop 19)

theorem alloc_tail_exact : allocTail =
    allocWriteFragment ++ allocCountFragment ++ allocReturnFragment := by decide +kernel

def allocatedStore (s : StoreRecord) (m : Memory) (next countIndex : Nat) (countGlobal : Global)
    (p q : Ptr) : StoreRecord :=
  writeGlobal (updSMem s (updateListAt s.mems 0 (cellMemory m next p q)))
    countIndex countGlobal (.int32 (BitVec.ofNat 32 (next+1)))

/-- Actual decoded alloc suffix executes and represents the source allocation.
The prefix's tick/require/ensure calls remain separate proof duties. -/
theorem alloc_tail_correct (s : StoreRecord) (f : Frame) (m : Memory) (heap : Heap)
    (next countIndex : Nat) (countGlobal : Global) (p q : Ptr)
    (stored : HeapStored heap next (memoryView m.data))
    (localIndex : f.locs[2]? = some (.int32 (BitVec.ofNat 32 next)))
    (ha : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (cellAddress next))))
    (hp : f.locs[0]? = some (.int32 (runtimeWord p)))
    (hq : f.locs[1]? = some (.int32 (runtimeWord q)))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (countBinding : f.inst.globs[1]? = some countIndex)
    (countLookup : s.globals[countIndex]? = some countGlobal)
    (fits : cellAddress next < 4294967296) (bounds : cellAddress next+8 ≤ lengthMem m) :
    ReduceTrans (s,f,allocTail)
      (allocatedStore s m next countIndex countGlobal p q,f,[const32 (runtimeWord (.cell next))]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory m next p q).data) := by
  obtain ⟨writes,representation⟩ := alloc_write_fragment_correct s f m heap next p q stored ha hp hq
    memoryBinding memoryLookup fits bounds
  let s1 := updSMem s (updateListAt s.mems 0 (cellMemory m next p q))
  have count : ReduceTrans (s1,f,allocCountFragment)
      (allocatedStore s m next countIndex countGlobal p q,f,[]) :=
    alloc_count_execution s1 f next countIndex countGlobal localIndex countBinding countLookup
  have result := alloc_return_execution (allocatedStore s m next countIndex countGlobal p q) f next localIndex
  have writes' : ReduceTrans (s,f,allocWriteFragment ++ allocCountFragment ++ allocReturnFragment)
      (s1,f,allocCountFragment ++ allocReturnFragment) := by
    simpa only [List.append_assoc, List.nil_append] using
      reduceTrans_append writes (allocCountFragment ++ allocReturnFragment)
  have count' : ReduceTrans (s1,f,allocCountFragment ++ allocReturnFragment)
      (allocatedStore s m next countIndex countGlobal p q,f,allocReturnFragment) := by
    simpa only [List.nil_append] using reduceTrans_append count allocReturnFragment
  refine ⟨?_,representation⟩
  rw [alloc_tail_exact]
  exact (writes'.trans count').trans result

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_count_fragment_exact
#print axioms SectorLisp.WasmBridge.alloc_count_execution
#print axioms SectorLisp.WasmBridge.alloc_tail_exact
#print axioms SectorLisp.WasmBridge.alloc_tail_correct
