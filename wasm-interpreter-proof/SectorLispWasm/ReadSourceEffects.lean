import SectorLispWasm.ReadCost

namespace SectorLisp.WasmBridge
open Wasm

/-- Source-only queue, ordered I/O and monotone heap/name-frontier observations.
The consumed prefix is bounded by the original queue, independently of a machine execution. -/
structure ReadSourceEffects (context : AssemblyReader.ReaderContext)
    (st out : AssemblyReader.ReaderState) (events : List X86.BiosEvent) (consumed : Nat) : Prop where
  bound : consumed≤st.eval.world.keys.length
  keys : out.eval.world.keys=st.eval.world.keys.drop consumed
  events : events=(st.eval.world.keys.take consumed).flatMap (AssemblyReader.keyEvents context)
  teletype : out.eval.world.teletype=st.eval.world.teletype++
    (st.eval.world.keys.take consumed).flatMap (AssemblyReader.keyRequests context)
  heap : st.eval.data.next≤out.eval.data.next
  frontier : st.finish≤out.finish

theorem ReadSourceEffects.refl (context : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState) :
    ReadSourceEffects context st st [] 0 := by constructor <;> simp

theorem ReadSourceEffects.scan (context : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (result : X86.TokenScanResult) (source : X86.scanToken st.pending [] st.eval.world.keys=some result) :
    ReadSourceEffects context st (AssemblyReader.scanState context st result)
      (AssemblyReader.scanEvents context st result) result.consumed := by
  obtain ⟨positive,bound,keys⟩:=X86.scan_token_consumed source
  exact ⟨bound,keys,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem ReadSourceEffects.intern (context : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (token : List X86.Byte) : ReadSourceEffects context st (AssemblyReader.internState st token) [] 0 := by
  have frontier : st.finish≤(X86.internName token st.records st.finish).finish := by
    unfold X86.internName
    split <;> dsimp <;> omega
  refine ⟨by simp,by simp [AssemblyReader.internState],by simp,
    by simp [AssemblyReader.internState],Nat.le_refl _,frontier⟩

theorem ReadSourceEffects.alloc (context : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (head tail : Ptr) : ReadSourceEffects context st (AssemblyReader.allocState st head tail) [] 0 := by
  constructor <;> simp [AssemblyReader.allocState,AssemblyLisp.alloc,Lisp.alloc]

theorem ReadSourceEffects.trans {context : AssemblyReader.ReaderContext}
    {st middle out : AssemblyReader.ReaderState} {firstEvents secondEvents : List X86.BiosEvent} {first second : Nat}
    (left : ReadSourceEffects context st middle firstEvents first)
    (right : ReadSourceEffects context middle out secondEvents second) :
    ReadSourceEffects context st out (firstEvents++secondEvents) (first+second) := by
  have secondBound:=right.bound
  rw [left.keys,List.length_drop] at secondBound
  refine ⟨by have h:=left.bound; omega,?_,?_,?_,Nat.le_trans left.heap right.heap,
    Nat.le_trans left.frontier right.frontier⟩
  · rw [right.keys,left.keys,List.drop_drop]
  · rw [left.events,right.events,left.keys,←List.flatMap_append,←List.take_add]
  · rw [right.teletype,left.teletype,left.keys,List.append_assoc,←List.flatMap_append,←List.take_add]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ReadSourceEffects.refl
#print axioms SectorLisp.WasmBridge.ReadSourceEffects.scan
#print axioms SectorLisp.WasmBridge.ReadSourceEffects.intern
#print axioms SectorLisp.WasmBridge.ReadSourceEffects.alloc
#print axioms SectorLisp.WasmBridge.ReadSourceEffects.trans
