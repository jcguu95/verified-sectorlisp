import SectorLispWasm.Ensure
import SectorLispWasm.AbortCore

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

private def growCode : List AdministrativeInstruction :=
  [.basic (.getLocal 1),.basic (.currentMemory 0),.basic (.binop .i32 (.i .sub)),
   .basic (.growMemory 0),.basic (.setLocal 2)]

private def checkCode : List AdministrativeInstruction :=
  [.basic (.getLocal 2),const32 (-1),.basic (.relop .i32 (.i .ne)),
   const32 18,.basic (.getLocal 0),.basic (.call 5)]

/-- Actual growth arm takes the permitted memory.grow failure step, records -1
in local2 and reaches abort4 with exact code18/end detail. Store is unchanged.
This constructs a failure execution; it does not assert that growth must fail. -/
theorem ensure_growth_failure_abort (s : StoreRecord) (f : Frame) (m : Memory)
    (pages old requireAddress abortAddress : Nat) (finish : I32)
    (pageLocal : f.locs[1]? = some (.int32 (BitVec.ofNat 32 pages)))
    (endLocal : f.locs[0]? = some (.int32 finish)) (locals : 2 < f.locs.length)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32)
    (oldFits : old < 65536) (pageFits : pages < 65536) (larger : old ≤ pages)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    ∃ out hole, ReduceTrans (s,f,toEList EnsureBody.growth)
      (s,setLocalFrame f 2 (.int32 (-1)),out) ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
        [.int32 18,.int32 finish] hole) := by
  let pw := BitVec.ofNat 32 pages
  let ow := BitVec.ofNat 32 old
  let sub : AdministrativeInstruction := .basic (.binop .i32 (.i .sub))
  let grow : AdministrativeInstruction := .basic (.growMemory 0)
  let put : AdministrativeInstruction := .basic (.setLocal 2)
  let f2 := setLocalFrame f 2 (.int32 (-1))
  let s2 := s
  have oldWord : ow.toNat = old := Nat.mod_eq_of_lt (by omega)
  have subtraction : pw-ow = BitVec.ofNat 32 (pages-old) :=
    BitVec.ofNat_sub_ofNat_of_le pages old (by omega) larger
  have size : memSize m = old := by simp [memSize,wholePages,pageSize]
  have h1 : ReduceTuple (s,f,growCode)
      (s,f,[const32 pw,.basic (.currentMemory 0),sub,grow,put]) := by
    simpa only [ReduceTuple,growCode,pw,const32,sub,grow,put,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal pageLocal) [.basic (.currentMemory 0),sub,grow,put]
  have h2 : ReduceTuple (s,f,[const32 pw,.basic (.currentMemory 0),sub,grow,put])
      (s,f,[const32 pw,const32 ow,sub,grow,put]) := by
    simpa only [ReduceTuple,ow,List.cons_append,List.nil_append] using
      reduce_context (memory_size_step s f m old memoryBinding memoryLookup wholePages (by omega) address)
        [const32 pw] [sub,grow,put] rfl
  have h3 : ReduceTuple (s,f,[const32 pw,const32 ow,sub,grow,put])
      (s,f,[const32 (BitVec.ofNat 32 (pages-old)),grow,put]) := by
    simpa only [ReduceTuple,sub,subtraction,List.cons_append,List.nil_append] using
      reduce_append (sub_step s f pw ow) [grow,put]
  have failureWord : (Int.mone : I32)=(-1 : I32) := by decide +kernel
  have h4 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (pages-old)),grow,put])
      (s2,f,[const32 (-1),put]) := by
    simpa only [ReduceTuple,s2,ow,grow,size,const32,AddressOperand.value,AddressOperand.failure,failureWord,List.cons_append,List.nil_append] using
      reduce_append (Reduce.growMemoryFailure (s := s) (f := f) (x := 0)
        (c := .i32 (BitVec.ofNat 32 (pages-old)))) [put]
  have h5 : ReduceTuple (s2,f,[const32 (-1),put]) (s2,f2,[]) := Reduce.setLocal rfl locals rfl
  have growExec : ReduceTrans (s,f,growCode) (s2,f2,[]) :=
    .tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5
  let rel : AdministrativeInstruction := .basic (.relop .i32 (.i .ne))
  let getEnd : AdministrativeInstruction := .basic (.getLocal 0)
  let call : AdministrativeInstruction := .basic (.call 5)
  have c1 : ReduceTuple (s2,f2,checkCode)
      (s2,f2,[const32 (-1),const32 (-1),rel,const32 18,getEnd,call]) := by
    have local2 : f2.locs[2]? = some (.int32 (-1)) := by simp [f2,setLocalFrame,locals]
    simpa only [ReduceTuple,checkCode,rel,getEnd,call,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal local2) [const32 (-1),rel,const32 18,getEnd,call]
  have neq : wasmBool (appRelop (.i .ne) (.int32 (-1)) (.int32 (-1))) = (0 : I32) := by
    simp [appRelop,appRelopI,Int.ine,Int.ieq,wasmBool]
  have c2 : ReduceTuple (s2,f2,[const32 (-1),const32 (-1),rel,const32 18,getEnd,call])
      (s2,f2,[const32 0,const32 18,getEnd,call]) := by
    simpa only [ReduceTuple,rel,const32,neq,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 (-1)) (v2 := .int32 (-1))
        (t := .i32) (op := .i .ne) rfl rfl rfl)) [const32 18,getEnd,call]
  have c3 : ReduceTuple (s2,f2,[const32 0,const32 18,getEnd,call])
      (s2,f2,[const32 0,const32 18,const32 finish,call]) := by
    have end2 : f2.locs[0]? = some (.int32 finish) := by
      simpa only [f2,setLocalFrame_other _ 2 0 _ (by decide)] using endLocal
    simpa only [ReduceTuple,getEnd,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal end2) [const32 0,const32 18] [call] rfl
  have checks : ReduceTrans (s2,f2,checkCode)
      (s2,f2,[const32 0,const32 18,const32 finish,.basic (.call 5)]) :=
    .tail (.tail (.tail .refl c1) c2) c3
  have rb : f2.inst.funcs[5]?=some requireAddress := requireBinding
  have ab : f2.inst.funcs[4]?=some abortAddress := abortBinding
  obtain ⟨out,hole,failed,pending⟩ := require_zero_abort_path s2 f2 f.inst 18 finish
    requireAddress abortAddress rb requireClosure ab abortClosure
  have growFirst : ReduceTrans (s,f,growCode ++ checkCode) (s2,f2,checkCode) := by
    simpa only [List.nil_append] using reduceTrans_append growExec checkCode
  have shape : toEList EnsureBody.growth = growCode ++ checkCode := rfl
  rw [shape]
  exact ⟨out,hole,(growFirst.trans checks).trans failed,pending⟩

/-- Complete actual ensure body, including rounding, branch selection and the
failed growth arm. Its temporary locals are retained at the abort boundary;
all memory, globals and function records remain the original store. -/
theorem ensure_body_growth_failure_abort (s : StoreRecord) (f : Frame) (m : Memory)
    (finish : I32) (old requireAddress abortAddress : Nat)
    (endLocal : f.locs[0]?=some (.int32 finish)) (locals : 2<f.locs.length)
    (binding : f.inst.memory[0]?=some 0) (found : s.mems[0]?=some m)
    (wholePages : lengthMem m=old*pageSize) (address : m.type.address=.i32)
    (oldFits : old<65536) (nowrap : finish.toNat+65535<4294967296)
    (grow : old<ceilingPages finish.toNat)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    ∃ out hole, ReduceTrans (s,f,toEList EnsureBody.body)
      (s,setLocalFrame (setLocalFrame f 1 (.int32 (ensurePageWord finish))) 2 (.int32 (-1)),out) ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
        [.int32 18,.int32 finish] hole) := by
  let pages := ceilingPages finish.toNat
  let f1 := setLocalFrame f 1 (.int32 (ensurePageWord finish))
  let f2 := setLocalFrame f1 2 (.int32 (-1))
  have pf : pages<65536 := ceilingPages_fits finish nowrap
  have pageWord : ensurePageWord finish=BitVec.ofNat 32 pages := by
    apply BitVec.eq_of_toNat_eq
    rw [ensurePageWord_toNat finish nowrap]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have local1 : f1.locs[1]?=some (.int32 (BitVec.ofNat 32 pages)) := by
    simp only [f1,setLocalFrame,pageWord]
    exact List.getElem?_set_self (by omega)
  have local0 : f1.locs[0]?=some (.int32 finish) := by
    simpa only [f1,setLocalFrame_other _ 1 0 _ (by decide)] using endLocal
  have localCount : 2<f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have arithmetic := ensure_prefix_execution s f finish endLocal (by omega)
  have arithmetic' : ReduceTrans (s,f,toEList EnsureBody.prefixCode++ensureCondition)
      (s,f1,ensureCondition) := by
    simpa only [List.nil_append] using reduceTrans_append arithmetic ensureCondition
  have condition := ensure_condition_execution s f1 m pages old local1 binding found wholePages address oldFits pf
  have choose : ReduceTuple
      (s,f1,[const32 (wasmBool (decide (old<pages))),.basic (.if_ (.result none) EnsureBody.growth [])])
      (s,f1,[.basic (.block (.result none) EnsureBody.growth)]) := by
    simpa [ReduceTuple,grow,pages,wasmBool,const32,Int.one,Int.zero] using
      (Reduce.simple (s := s) (f := f1) (ReduceSimple.ifTrue (n := 1) (by decide)
        (tf := .result none) (e1s := EnsureBody.growth) (e2s := [])))
  have enter : ReduceTuple (s,f1,[.basic (.block (.result none) EnsureBody.growth)])
      (s,f1,[.label 0 [] (toEList EnsureBody.growth)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  obtain ⟨out,hole,path,pending⟩ := ensure_growth_failure_abort s f1 m pages old requireAddress
    abortAddress finish local1 local0 localCount binding found wholePages address oldFits pf
    (by dsimp [pages];omega) requireBinding requireClosure abortBinding abortClosure
  have bodyShape : toEList EnsureBody.body=toEList EnsureBody.prefixCode++ensureCondition := by
    simp only [EnsureBody.body,toEList,List.map_append,ensureCondition,List.map_cons,List.map_nil]
  refine ⟨[.label 0 [] out],.label [] 0 [] hole [],?_,?_⟩
  · rw [bodyShape]
    exact (((arithmetic'.trans condition).tail choose).tail enter).trans (reduceTrans_label_context path 0)
  · have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
        [.int32 18,.int32 finish]] := (of_to_val _ _ pending).symm
    rw [source]
    exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 18,.int32 finish]
      (.label [] 0 [] hole []))

/-- Complete concrete native ensure7 call can take the permitted failing growth
branch. No failed state, future execution or certificate is supplied. Its final
caller and entire store/world are retained, and all continuations are empty. -/
theorem ensure_call_growth_failure_terminal (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (inst : Instance) (m : Memory) (finish : I32)
    (old ensureAddress requireAddress abortAddress : Nat)
    (ensureBinding : caller.inst.funcs[7]?=some ensureAddress)
    (ensureClosure : s.funcs[ensureAddress]?=some
      (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body))
    (memoryBinding : inst.memory[0]?=some 0) (memoryLookup : s.mems[0]?=some m)
    (wholePages : lengthMem m=old*pageSize) (address : m.type.address=.i32)
    (oldFits : old<65536) (nowrap : finish.toNat+65535<4294967296)
    (grow : old<ceilingPages finish.toNat)
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,[const32 finish,.basic (.call 7)],world⟩
      ⟨s,caller,out,world⟩ ∧ ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  let entry : Frame := ⟨[.int32 finish]++nZeros [.i32,.i32],inst⟩
  let finished := setLocalFrame (setLocalFrame entry 1 (.int32 (ensurePageWord finish))) 2 (.int32 (-1))
  obtain ⟨out,hole,path,pending⟩ := ensure_body_growth_failure_abort s entry m finish old requireAddress
    abortAddress rfl (by simp [entry,nZeros]) memoryBinding memoryLookup wholePages address oldFits nowrap grow
    requireBinding requireClosure abortBinding abortClosure
  have call : ReduceTuple (s,caller,[const32 finish,.basic (.call 7)])
      (s,caller,[const32 finish,.invoke ensureAddress]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call ensureBinding) [const32 finish] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 finish,.invoke ensureAddress])
      (s,caller,[.local 0 entry [.label 0 [] (toEList EnsureBody.body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body)
      [.i32] [.i32,.i32] [.int32 finish] 1 2 (nZeros [.i32,.i32]) inst
      ensureClosure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have before : ReduceTrans (s,caller,[const32 finish,.basic (.call 7)])
      (s,caller,[.local 0 entry [.label 0 [] (toEList EnsureBody.body)]]) :=
    .tail (.tail .refl call) invoke
  have wrapped : AbortPath s caller [const32 finish,.basic (.call 7)] 18 finish := by
    refine ⟨[.local 0 finished [.label 0 [] out]],.local [] 0 finished (.label [] 0 [] hole []) [],?_,?_⟩
    · exact before.trans (reduceTrans_native_context path caller 0)
    · have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
          [.int32 18,.int32 finish]] := (of_to_val _ _ pending).symm
      rw [source]
      exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 18,.int32 finish]
        (.local [] 0 finished (.label [] 0 [] hole []) []))
  exact wrapped.browser_terminal b world

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensure_growth_failure_abort

#print axioms SectorLisp.WasmBridge.ensure_body_growth_failure_abort
#print axioms SectorLisp.WasmBridge.ensure_call_growth_failure_terminal
