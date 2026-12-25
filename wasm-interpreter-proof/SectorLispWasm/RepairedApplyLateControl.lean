import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyAtomCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Original late primitive dispatch excludes every earlier tag and the CDR interval.
These conditions follow from builtinKind; noncanonical EQ symbols remain permitted. -/
theorem builtin_late_tags {symbol : Nat} {kind : AssemblyLisp.BuiltinKind}
    (source : AssemblyLisp.builtinKind symbol=kind) (late : kind=.cons ∨ kind=.eq) :
    symbol<50 ∧ symbol≠50 ∧ symbol≠23 ∧ symbol≠28 ∧ symbol≠34 ∧ 42≤symbol := by
  have notResolve : kind≠.resolve := by rcases late with rfl|rfl <;> decide
  have notAtom : kind≠.atom := by rcases late with rfl|rfl <;> decide
  have notRead : kind≠.read := by rcases late with rfl|rfl <;> decide
  have notPrint : kind≠.print := by rcases late with rfl|rfl <;> decide
  have notCar : kind≠.car := by rcases late with rfl|rfl <;> decide
  have notCdr : kind≠.cdr := by rcases late with rfl|rfl <;> decide
  have low:=builtin_low_tag source notResolve
  have atom : symbol≠50 := by
    intro same; subst symbol; exact notAtom source.symm
  have read : symbol≠23 := by
    intro same; subst symbol; exact notRead source.symm
  have print : symbol≠28 := by
    intro same; subst symbol; exact notPrint source.symm
  have car : symbol≠34 := by
    intro same; subst symbol; exact notCar source.symm
  have interval : 42≤symbol := by
    by_cases before : symbol<42
    · simp only [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,ite_false,atom,print,read,car,before,ite_true] at source
      exact False.elim (notCdr source.symm)
    · omega
  exact ⟨by omega,atom,read,print,car,interval⟩

/-- Original CONS is tag42, while EQ includes every43..49 late symbol. -/
theorem builtin_cons_tag {symbol : Nat} (source : AssemblyLisp.builtinKind symbol=.cons) : symbol=42 := by
  obtain ⟨low,atom,read,print,car,interval⟩:=builtin_late_tags source (.inl rfl)
  by_cases same : symbol=42
  · exact same
  · simp only [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,ite_false,atom,print,read,car,
      show ¬symbol<42 from by omega,same] at source
    cases source

theorem builtin_eq_tags {symbol : Nat} (source : AssemblyLisp.builtinKind symbol=.eq) :
    43≤symbol ∧ symbol<50 := by
  obtain ⟨low,atom,read,print,car,interval⟩:=builtin_late_tags source (.inr rfl)
  have different : symbol≠42 := by intro same; subst symbol; cases source
  exact ⟨by omega,low⟩

/-- Execute ALL earlier atom/read/print/car/CDR checks before the second-argument fetch. -/
theorem apply_late_select (s : StoreRecord) (f : Frame) (symbol : Nat) (kind : AssemblyLisp.BuiltinKind)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=kind) (late : kind=.cons ∨ kind=.eq) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 15)) (s,f,toEList (EvalCallBody.apply.drop 35)) := by
  obtain ⟨low,notAtom,notRead,notPrint,notCar,interval⟩:=builtin_late_tags source late
  have condition0 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notAtom] using apply_low_tag_eq symbol 50 (by omega) (by decide)
  have check0:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 50 .eq EvalCallBody.atom function condition0
  have condition1 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 23)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notRead] using apply_low_tag_eq symbol 23 (by omega) (by decide)
  have check1:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 23 .eq EvalCallBody.read function condition1
  have condition2 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 28)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notPrint] using apply_low_tag_eq symbol 28 (by omega) (by decide)
  have check2:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 28 .eq EvalCallBody.print function condition2
  have condition3 : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 34)=false := by
    simpa [BitVec.ofNat_eq_ofNat,notCar] using apply_low_tag_eq symbol 34 (by omega) (by decide)
  have check3:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 34 .eq EvalCallBody.car function condition3
  have condition4 : appRelop (.i (.lt .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 42)=false := by
    change decide ((runtimeWord (.atom symbol)).toNat<42)=false
    rw [runtimeWord_toNat (by change symbol<32768; omega : Encodable (.atom symbol))]
    change decide (symbol<42)=false
    simp [show ¬symbol<42 from by omega]
  have check4:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 42 (.lt .u) EvalCallBody.cdr function condition4
  let rest:=toEList (EvalCallBody.apply.drop 35)
  have path4:=reduceTrans_append check4 rest
  have path3:=(reduceTrans_append check3 (toEList (localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path4
  have path2:=(reduceTrans_append check2 (toEList (localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path3
  have path1:=(reduceTrans_append check1 (toEList (localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path2
  have path0:=(reduceTrans_append check0 (toEList (localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr)++rest)).trans path1
  have code : EvalCallBody.apply.drop 15=localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++localRelationCheck 0 34 .eq EvalCallBody.car++localRelationCheck 0 42 (.lt .u) EvalCallBody.cdr++EvalCallBody.apply.drop 35 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,List.nil_append,rest] using path0

/-- Exact original second-argument fetch, including its discarded cdr11 result. -/
def applySecondFields : Wasm.Expr := [.getLocal 7,.call 10,.setLocal 8,.getLocal 7,.call 11,.drop]

theorem apply_second_fields (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (f : Frame) (rest second tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (instanceEq : f.inst=env.inst)
    (saved : f.locs[7]?=some (.int32 (runtimeWord rest))) (locals : 8<f.locs.length)
    (found : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    ReduceTrans (s,f,toEList applySecondFields) (s,setLocalFrame f 8 (.int32 (runtimeWord second)),[]) := by
  let f8:=setLocalFrame f 8 (.int32 (runtimeWord second))
  have fields:=memory.fields state.toReadRuntimeState f instanceEq found
  have first:=binding_field_save s f (runtimeWord rest) (runtimeWord second) 7 10 8 saved locals fields.1
  have saved8 : f8.locs[7]?=some (.int32 (runtimeWord rest)) := by
    rw [setLocalFrame_other f 8 7 _ (by decide)]; exact saved
  have fields8:=memory.fields state.toReadRuntimeState f8 instanceEq found
  have read : ReduceTuple (s,f8,toEList [.getLocal 7,.call 11,.drop])
      (s,f8,[const32 (runtimeWord rest),.basic (.call 11),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved8) [.basic (.call 11),.basic .drop]
  have dropped : ReduceTuple (s,f8,[const32 (runtimeWord tail),.basic .drop]) (s,f8,[]) :=
    .simple (.drop (v:=.int32 (runtimeWord tail)))
  have last : ReduceTrans (s,f8,toEList [.getLocal 7,.call 11,.drop]) (s,f8,[]) :=
    ((FromMathlib.Relation.ReflTransGen.tail .refl read).trans
      (reduceTrans_append fields8.2 [.basic .drop])).tail dropped
  simpa only [ReduceTrans,ReduceTuple,applySecondFields,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,f8] using
    (reduceTrans_append first (toEList [.getLocal 7,.call 11,.drop])).trans last

def applyLateFrame (inst : Instance) (symbol : Nat) (arguments environment first rest second : Ptr) : Frame :=
  setLocalFrame (applyLowFieldsFrame inst symbol arguments environment first rest) 8 (.int32 (runtimeWord second))

/-- Complete native19 entry/tick, every earlier tag check and BOTH source argument
fetches to the original CONS/EQ selector. Every native field call is constructed. -/
theorem apply_late_call_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (symbol : Nat) (kind : AssemblyLisp.BuiltinKind)
    (arguments environment first rest second tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (source : AssemblyLisp.builtinKind symbol=kind) (late : kind=.cons ∨ kind=.eq)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
      const32 (runtimeWord environment),.basic (.call 19)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (applyLateFrame env.inst symbol arguments environment first rest second)
          [.label 1 [] (toEList (EvalCallBody.apply.drop 41))]]) := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLowFieldsFrame env.inst symbol arguments environment first rest
  have notResolve : kind≠.resolve := by rcases late with rfl|rfl <;> decide
  have entry:=apply_low_call_prefix env semantic fuel finish steps cache pending scratch hits s m caller symbol
    arguments environment first rest state memory positive instanceEq (builtin_low_tag source notResolve) found
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLowFieldsFrame,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have select:=apply_late_select s1 f symbol kind function source late
  have saved : f.locs[7]?=some (.int32 (runtimeWord rest)) := by simp [f,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have locals : 8<f.locs.length := by simp [f,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have fields:=apply_second_fields env semantic (fuel-1) finish (steps+1) cache pending scratch hits s1 m f rest second tail
    (state.afterTick positive) memory rfl saved locals secondFound
  have code : EvalCallBody.apply.drop 35=applySecondFields++EvalCallBody.apply.drop 41 := rfl
  have continued:=reduceTrans_append fields (toEList (EvalCallBody.apply.drop 41))
  have fieldsRest : ReduceTrans (s1,f,toEList (EvalCallBody.apply.drop 35))
      (s1,applyLateFrame env.inst symbol arguments environment first rest second,toEList (EvalCallBody.apply.drop 41)) := by
    rw [code]
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,f,applyLateFrame] using continued
  exact entry.trans (reduceTrans_native_context (select.trans fieldsRest) caller 1)

/-- Actual CONS42 comparison selects the original allocation block. -/
theorem apply_cons_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=.cons) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 41))
      (s,f,[.basic (.block (.result none) EvalCallBody.cons)]++toEList (EvalCallBody.apply.drop 45)) := by
  have tag:=builtin_cons_tag source
  have condition : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 42)=true := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 42 (by omega) (by decide)
  have selected:=local_relation_true s f 0 (runtimeWord (.atom symbol)) 42 .eq EvalCallBody.cons function condition
  have code : EvalCallBody.apply.drop 41=localRelationCheck 0 42 .eq EvalCallBody.cons++EvalCallBody.apply.drop 45 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append] using
    reduceTrans_append selected (toEList (EvalCallBody.apply.drop 45))

/-- Every original EQ interval tag skips CONS42 and reaches the exact EQ tail. -/
theorem apply_eq_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=.eq) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 41)) (s,f,toEList (EvalCallBody.apply.drop 45)) := by
  obtain ⟨after,low⟩:=builtin_eq_tags source
  have condition : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 42)=false := by
    simpa [BitVec.ofNat_eq_ofNat,show symbol≠42 from by omega] using apply_low_tag_eq symbol 42 (by omega) (by decide)
  have selected:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 42 .eq EvalCallBody.cons function condition
  have code : EvalCallBody.apply.drop 41=localRelationCheck 0 42 .eq EvalCallBody.cons++EvalCallBody.apply.drop 45 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
    reduceTrans_append selected (toEList (EvalCallBody.apply.drop 45))

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_late_tags
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_cons_tag
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_eq_tags
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_late_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_second_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_late_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cons_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_eq_select
