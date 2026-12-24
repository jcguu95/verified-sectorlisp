import SectorLispWasm.CopyReady

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copyReturnCode : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 36)

theorem copy_return_code_exact : copyReturnCode =
    [const32 32768,.basic (.getLocal 0),.basic (.getLocal 7),.basic (.getLocal 1),
      .basic (.binop .i32 (.i .sub)),.basic (.binop .i32 (.i .add)),const32 4,
      .basic (.binop .i32 (.i .mul)),.basic (.binop .i32 (.i .add))] := by decide +kernel

/-- Original word arithmetic returns the logical destination, rather than its staging index. -/
theorem copy_return_word (mark base next : Nat) (baseFits : base < 4294967296) (order : base ≤ next) :
    (32768 : I32) + (BitVec.ofNat 32 mark + (BitVec.ofNat 32 next - BitVec.ofNat 32 base))*4 =
      runtimeWord (.cell (mark+(next-base))) := by
  rw [BitVec.ofNat_sub_ofNat_of_le next base baseFits order,← BitVec.ofNat_add]
  change BitVec.ofNat 32 32768 + BitVec.ofNat 32 (mark+(next-base)) * BitVec.ofNat 32 4 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
  simp only [runtimeWord,SlispCompiler.pointerWord,Nat.mul_comm]

/-- Full actual logical-pointer return suffix after the original count was saved at local7. -/
theorem copy_return_execution (s : StoreRecord) (f : Frame) (mark base next : Nat)
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (saved : f.locs[7]? = some (.int32 (BitVec.ofNat 32 next)))
    (limit : f.locs[1]? = some (.int32 (BitVec.ofNat 32 base)))
    (baseFits : base < 4294967296) (order : base ≤ next) :
    ReduceTrans (s,f,copyReturnCode)
      (s,f,[const32 (runtimeWord (.cell (mark+(next-base))))]) := by
  let a := BitVec.ofNat 32 mark
  let n := BitVec.ofNat 32 next
  let d := BitVec.ofNat 32 base
  let sub : AdministrativeInstruction := .basic (.binop .i32 (.i .sub))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let rest := [const32 4,mul,add]
  have h1 : ReduceTuple (s,f,copyReturnCode)
      (s,f,[const32 32768,const32 a,.basic (.getLocal 7),.basic (.getLocal 1),sub,add] ++ rest) := by
    rw [copy_return_code_exact]
    simpa only [ReduceTuple,a,sub,add,mul,rest,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal marker) [const32 32768]
        [.basic (.getLocal 7),.basic (.getLocal 1),sub,add,const32 4,mul,add] rfl
  have h2 : ReduceTuple
      (s,f,[const32 32768,const32 a,.basic (.getLocal 7),.basic (.getLocal 1),sub,add] ++ rest)
      (s,f,[const32 32768,const32 a,const32 n,.basic (.getLocal 1),sub,add] ++ rest) := by
    simpa only [ReduceTuple,n,const32,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (Reduce.getLocal saved) [const32 32768,const32 a]
        ([.basic (.getLocal 1),sub,add] ++ rest) (by simp [constList,isConst,const32])
  have h3 : ReduceTuple (s,f,[const32 32768,const32 a,const32 n,.basic (.getLocal 1),sub,add] ++ rest)
      (s,f,[const32 32768,const32 a,const32 n,const32 d,sub,add] ++ rest) := by
    simpa only [ReduceTuple,d,const32,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (Reduce.getLocal limit) [const32 32768,const32 a,const32 n]
        ([sub,add] ++ rest) (by simp [constList,isConst,const32])
  have h4 : ReduceTuple (s,f,[const32 32768,const32 a,const32 n,const32 d,sub,add] ++ rest)
      (s,f,[const32 32768,const32 a,const32 (n-d),add] ++ rest) := by
    simpa only [ReduceTuple,sub,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (sub_step s f n d) [const32 32768,const32 a] ([add] ++ rest)
        (by simp [constList,isConst,const32])
  have h5 : ReduceTuple (s,f,[const32 32768,const32 a,const32 (n-d),add] ++ rest)
      (s,f,[const32 32768,const32 (a+(n-d))] ++ rest) := by
    simpa only [ReduceTuple,add,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (add_step s f a (n-d)) [const32 32768] rest rfl
  have h6 : ReduceTuple (s,f,[const32 32768,const32 (a+(n-d))] ++ rest)
      (s,f,[const32 32768,const32 ((a+(n-d))*4),add]) := by
    simpa only [ReduceTuple,rest,mul,List.cons_append,List.nil_append] using
      reduce_context (mul_step s f (a+(n-d)) 4) [const32 32768] [add] rfl
  have h7 : ReduceTuple (s,f,[const32 32768,const32 ((a+(n-d))*4),add])
      (s,f,[const32 (runtimeWord (.cell (mark+(next-base))))]) := by
    simpa only [ReduceTuple,add,a,n,d,copy_return_word mark base next baseFits order] using
      add_step s f 32768 ((a+(n-d))*4)
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5) h6) h7

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_return_code_exact
#print axioms SectorLisp.WasmBridge.copy_return_word
#print axioms SectorLisp.WasmBridge.copy_return_execution
