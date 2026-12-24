import SectorLispWasm.PrintRuntime
import SectorLispWasm.NameRegisters

namespace SectorLisp.WasmBridge
open Wasm

def namePrefix : Wasm.Expr := [.call 6] ++ PrintBody.nameGuard ++ PrintBody.nameLoad

theorem name_prefix_exact : PrintBody.name = namePrefix ++ PrintBody.nameCheck ++ PrintBody.nameRecurse := rfl

/-- Actual tick, unsigned guard and byte load reach the original NUL check with the byte saved. -/
theorem name_prefix_execution (env : PrintRuntime) (s : StoreRecord) (f : Frame) (m : Memory)
    (fuel : Nat) (steps offset : I32) (state : PrintRuntimeState env fuel steps s m)
    (positive : 0 < fuel) (instanceEq : f.inst = env.inst)
    (saved : f.locs[0]? = some (.int32 offset)) (locals : 2 < f.locs.length)
    (atom : offset.toNat < 32768) (capacity : offset.toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList namePrefix)
      (printTickStore env s fuel steps,
        setLocalFrame f 2 (.int32 (extendedByte (memoryView m.data offset.toNat))),[]) ∧
    PrintRuntimeState env (fuel-1) (steps+1) (printTickStore env s fuel steps) m := by
  obtain ⟨tick,state1⟩ := state.tickExecution positive f instanceEq
  let s1 := printTickStore env s fuel steps
  have guard := name_guard_execution s1 f offset env.requireAddress saved atom
    (by rw [instanceEq]; exact env.requireBinding)
    (by rw [state1.funcs,instanceEq]; exact env.requireClosure)
  have loaded := local_byte_load s1 f m offset 0 2 saved locals
    (by rw [instanceEq]; exact env.memoryBinding) state1.memory capacity
  have first : ReduceTrans (s,f,toEList namePrefix)
      (s1,f,toEList PrintBody.nameGuard ++ toEList PrintBody.nameLoad) := by
    simpa only [namePrefix,toEList,List.map_append,List.map_cons,List.map_nil,List.nil_append,List.append_assoc,s1] using
      reduceTrans_append tick (toEList PrintBody.nameGuard ++ toEList PrintBody.nameLoad)
  have second : ReduceTrans (s1,f,toEList PrintBody.nameGuard ++ toEList PrintBody.nameLoad)
      (s1,f,toEList PrintBody.nameLoad) := by
    simpa only [List.nil_append] using reduceTrans_append guard (toEList PrintBody.nameLoad)
  exact ⟨(first.trans second).trans loaded,state1⟩

/-- Actual native entry, prefix and saved-byte frame; stops precisely before the original NUL check. -/
theorem name_native_prefix (env : PrintRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (fuel : Nat) (steps offset registers : I32) (state : PrintRuntimeState env fuel steps s m)
    (positive : 0 < fuel) (instanceEq : caller.inst = env.inst)
    (atom : offset.toNat < 32768) (capacity : offset.toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
      (printTickStore env s fuel steps,caller,[.local 1
        (setLocalFrame {inst := env.inst,locs := [.int32 offset,.int32 registers,.int32 (BitVec.ofNat 32 0)]}
          2 (.int32 (extendedByte (memoryView m.data offset.toNat))))
        [.label 1 [] (toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))]]) := by
  let args : List Wasm.Value := [.int32 offset,.int32 registers]
  let entry : Frame := {inst := env.inst,locs := args ++ nZeros [.i32]}
  have call : ReduceTuple (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
      (s,caller,[const32 offset,const32 registers,.invoke env.nameAddress]) := by
    simpa only [ReduceTuple,const32,List.append_nil,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call (by rw [instanceEq]; exact env.nameBinding))
        [const32 offset,const32 registers] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 offset,const32 registers,.invoke env.nameAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.name)]]) := by
    exact Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32] PrintBody.name)
      [.i32,.i32] [.i32] args args.length 1 (nZeros [.i32]) env.inst
      (by rw [state.funcs]; exact env.nameClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨body,_⟩ := name_prefix_execution env s entry m fuel steps offset state positive rfl
    (by simp [entry,args]) (by simp [entry,args,nZeros]) atom capacity
  have bodyRest := reduceTrans_append body (toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))
  have nested := reduceTrans_native_context bodyRest caller 1
  have execution := (.tail (.tail .refl call) invoke :
    ReduceTrans (s,caller,[const32 offset,const32 registers,.basic (.call 33)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.name)]]))
  have nested' : ReduceTrans
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.name)]])
      (printTickStore env s fuel steps,caller,[.local 1
        (setLocalFrame {inst := env.inst,locs := [.int32 offset,.int32 registers,.int32 (BitVec.ofNat 32 0)]}
          2 (.int32 (extendedByte (memoryView m.data offset.toNat))))
        [.label 1 [] (toEList (PrintBody.nameCheck ++ PrintBody.nameRecurse))]]) := by
    simpa only [name_prefix_exact,toEList,List.map_append,List.append_assoc,List.nil_append,
      entry,args,nZeros,bitzero,Int.zero,List.map_cons,List.map_nil,List.cons_append] using nested
  exact execution.trans nested'

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_prefix_exact
#print axioms SectorLisp.WasmBridge.name_prefix_execution
#print axioms SectorLisp.WasmBridge.name_native_prefix
