import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyPrintCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Every source primitive tag is in the original low dispatch window. -/
theorem builtin_low_tag {symbol : Nat} {kind : AssemblyLisp.BuiltinKind}
    (source : AssemblyLisp.builtinKind symbol=kind) (primitive : kind≠.resolve) : symbol≤50 := by
  by_cases high : 50<symbol
  · simp only [AssemblyLisp.builtinKind,high,ite_true] at source
    exact False.elim (primitive source.symm)
  · omega

/-- CAR's source dispatch tag is exact; no canonical-tag assumption is introduced. -/
theorem builtin_car_tag {symbol : Nat} (source : AssemblyLisp.builtinKind symbol=.car) : symbol=34 := by
  have low:=builtin_low_tag source (by decide)
  by_cases atom : symbol=50
  · simp [AssemblyLisp.builtinKind,atom] at source
  by_cases print : symbol=28
  · simp [AssemblyLisp.builtinKind,print] at source
  by_cases read : symbol=23
  · simp [AssemblyLisp.builtinKind,read] at source
  by_cases car : symbol=34
  · exact car
  by_cases cdr : symbol<42
  · simp [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,atom,print,read,car,cdr] at source
  by_cases cons : symbol=42 <;>
    simp [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,atom,print,read,car,cdr,cons] at source

/-- CDR includes all original interval tags, including noncanonical low symbols. -/
theorem builtin_cdr_tags {symbol : Nat} (source : AssemblyLisp.builtinKind symbol=.cdr) :
    symbol<42 ∧ symbol≠50 ∧ symbol≠28 ∧ symbol≠23 ∧ symbol≠34 := by
  have low:=builtin_low_tag source (by decide)
  by_cases atom : symbol=50
  · simp [AssemblyLisp.builtinKind,atom] at source
  by_cases print : symbol=28
  · simp [AssemblyLisp.builtinKind,print] at source
  by_cases read : symbol=23
  · simp [AssemblyLisp.builtinKind,read] at source
  by_cases car : symbol=34
  · simp [AssemblyLisp.builtinKind,car] at source
  by_cases cdr : symbol<42
  · exact ⟨cdr,atom,print,read,car⟩
  by_cases cons : symbol=42 <;>
    simp [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,atom,print,read,car,cdr,cons] at source

/-- Actual i32 tag equality agrees with source equality throughout the low window. -/
theorem apply_low_tag_eq (symbol tag : Nat) (low : symbol≤50) (tagLow : tag≤50) :
    appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 (BitVec.ofNat 32 tag))=decide (symbol=tag) := by
  have encoded : Encodable (.atom symbol) := by change symbol<32768; omega
  have tagFits : tag<4294967296 := by omega
  by_cases same : symbol=tag
  · subst tag; simp [appRelop,appRelopI,Int.ieq,runtimeWord,SlispCompiler.pointerWord]
  · have different : runtimeWord (.atom symbol)≠BitVec.ofNat 32 tag := by
      intro equal
      have numbers:=congrArg BitVec.toNat equal
      rw [runtimeWord_toNat encoded,BitVec.toNat_ofNat,Nat.mod_eq_of_lt tagFits] at numbers
      exact same numbers
    simp [appRelop,appRelopI,Int.ieq,different,same]

/-- Execute the original anonymous/resolve checks and both unconditional argument
field reads for every source low primitive, retaining saved locals6/7. -/
theorem apply_low_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (f : Frame) (symbol : Nat) (arguments first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (instanceEq : f.inst=env.inst)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (saved : f.locs[1]?=some (.int32 (runtimeWord arguments))) (locals : 7<f.locs.length)
    (low : symbol≤50) (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 1))
      (s,setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)),
        toEList (EvalCallBody.apply.drop 15)) := by
  have encoded : Encodable (.atom symbol) := by change symbol<32768; omega
  have anonymousCondition : appRelop (.i (.ge .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 32768)=false := by
    change (!decide ((runtimeWord (.atom symbol)).toNat<32768))=false
    rw [runtimeWord_toNat encoded]
    change (!decide (symbol<32768))=false
    simp [show symbol<32768 from by omega]
  have resolveCondition : appRelop (.i (.gt .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=false := by
    change decide ((runtimeWord (.atom symbol)).toNat>50)=false
    rw [runtimeWord_toNat encoded]
    change decide (50<symbol)=false
    simp [show ¬50<symbol from by omega]
  have anonymous:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 32768 (.ge .u)
    EvalCallBody.anonymous function anonymousCondition
  have resolve:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 50 (.gt .u)
    EvalCallBody.resolve function resolveCondition
  have fields:=apply_argument_fields env semantic fuel finish steps cache pending scratch hits s m f arguments first tail
    state memory instanceEq saved locals found
  let rest:=toEList (EvalCallBody.apply.drop 15)
  have fieldsRest:=reduceTrans_append fields rest
  have resolveRest:=(reduceTrans_append resolve (toEList applyArgumentFields++rest)).trans fieldsRest
  have combined:=(reduceTrans_append anonymous
    (toEList (localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve)++toEList applyArgumentFields++rest)).trans resolveRest
  have code : EvalCallBody.apply.drop 1=localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
    localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++EvalCallBody.apply.drop 15 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,List.nil_append,rest] using combined

/-- Actual CAR selection for every original source dispatch tag. -/
theorem apply_car_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=.car) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 15))
      (s,f,[.basic (.block (.result none) EvalCallBody.car)]++toEList (EvalCallBody.apply.drop 31)) := by
  have low:=builtin_low_tag source (by decide)
  have tag:=builtin_car_tag source
  have condition0 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=false := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 50 low (by decide)
  have check0:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 50 .eq EvalCallBody.atom function condition0
  have condition1 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 23)=false := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 23 low (by decide)
  have check1:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 23 .eq EvalCallBody.read function condition1
  have condition2 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 28)=false := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 28 low (by decide)
  have check2:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 28 .eq EvalCallBody.print function condition2
  have condition3 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 34)=true := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 34 low (by decide)
  have check3:=local_relation_true s f 0 (runtimeWord (.atom symbol)) 34 .eq EvalCallBody.car function condition3
  let rest:=toEList (EvalCallBody.apply.drop 31)
  have path3:=reduceTrans_append check3 rest
  have path2:=(reduceTrans_append check2 (toEList (localRelationCheck 0 34 .eq EvalCallBody.car)++rest)).trans path3
  have path1:=(reduceTrans_append check1 (toEList (localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car)++rest)).trans path2
  have path0:=(reduceTrans_append check0 (toEList (localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car)++rest)).trans path1
  have code : EvalCallBody.apply.drop 15=localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++EvalCallBody.apply.drop 31 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,List.nil_append,rest] using path0

/-- Actual CDR selection for every original source dispatch tag. -/
theorem apply_cdr_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=.cdr) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 15))
      (s,f,[.basic (.block (.result none) EvalCallBody.cdr)]++toEList (EvalCallBody.apply.drop 35)) := by
  have low:=builtin_low_tag source (by decide)
  obtain ⟨interval,notAtom,notPrint,notRead,notCar⟩:=builtin_cdr_tags source
  have condition0 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notAtom] using apply_low_tag_eq symbol 50 low (by decide)
  have check0:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 50 .eq EvalCallBody.atom function condition0
  have condition1 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 23)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notRead] using apply_low_tag_eq symbol 23 low (by decide)
  have check1:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 23 .eq EvalCallBody.read function condition1
  have condition2 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 28)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notPrint] using apply_low_tag_eq symbol 28 low (by decide)
  have check2:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 28 .eq EvalCallBody.print function condition2
  have condition3 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 34)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notCar] using apply_low_tag_eq symbol 34 low (by decide)
  have check3:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 34 .eq EvalCallBody.car function condition3
  have condition4 : appRelop (.i (.lt .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 42)=true := by
    change decide ((runtimeWord (.atom symbol)).toNat<42)=true
    rw [runtimeWord_toNat (by change symbol<32768; omega : Encodable (.atom symbol))]
    change decide (symbol<42)=true
    simp [interval]
  have check4:=local_relation_true s f 0 (runtimeWord (.atom symbol)) 42 (.lt .u) EvalCallBody.cdr function condition4
  let rest:=toEList (EvalCallBody.apply.drop 35)
  have path4:=reduceTrans_append check4 rest
  have path3:=(reduceTrans_append check3 (toEList (localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path4
  have path2:=(reduceTrans_append check2 (toEList (localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path3
  have path1:=(reduceTrans_append check1 (toEList (localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path2
  have path0:=(reduceTrans_append check0 (toEList (localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path1
  have code : EvalCallBody.apply.drop 15=localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr++EvalCallBody.apply.drop 35 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,List.nil_append,rest] using path0

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_low_tag
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_car_tag
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_cdr_tags
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_low_tag_eq
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_low_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_car_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cdr_select
