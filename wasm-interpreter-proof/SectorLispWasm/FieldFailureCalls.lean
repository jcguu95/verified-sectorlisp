import SectorLispWasm.AddrFieldFailure
import SectorLispWasm.AddrCountFailure
import SectorLispWasm.AddrFailure
import SectorLispWasm.FieldCell

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler SlispCompiler.Wasm

/-- Actual CAR/CDR closures and memory binding, extending the address failure bindings. -/
structure FieldFailureRuntime extends AddrFailureRuntime where
  carAddress : Nat
  cdrAddress : Nat
  carBinding : inst.funcs[10]?=some carAddress
  cdrBinding : inst.funcs[11]?=some cdrAddress
  carClosure : funcs[carAddress]?=some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.car)
  cdrClosure : funcs[cdrAddress]?=some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.cdr)
  memoryBinding : inst.memory[0]?=some 0

/-- Exhaustive guard failures of addr9, stated as actual input words, stored
halfwords and count globals. Constructors contain no machine run or future path.
A cell CAR/CDR word-load has no additional decoder8 call in the original code. -/
inductive FieldFailureTrigger (env : FieldFailureRuntime) (s : StoreRecord) (m : Memory)
    (p : I32) : I32 → I32 → Prop where
  | span (atom : p.toNat<32768) (outside : 32768≤p.toNat+3) :
      FieldFailureTrigger env s m p 5 p
  | first (room : p.toNat+3<32768) (memory : s.mems[0]?=some m)
      (capacity : p.toNat+2≤lengthMem m)
      (notAtom : 32768≤(halfAt m p.toNat).toNat)
      (unaligned : halfAt m p.toNat &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
      FieldFailureTrigger env s m p 6 (halfAt m p.toNat)
  | second (room : p.toNat+3<32768) (memory : s.mems[0]?=some m)
      (capacity : p.toNat+4≤lengthMem m)
      (validHead : (halfAt m p.toNat).toNat<32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0)
      (notAtom : 32768≤(halfAt m (p.toNat+2)).toNat)
      (unaligned : halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
      FieldFailureTrigger env s m p 6 (halfAt m (p.toNat+2))
  | unaligned (notAtom : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0) :
      FieldFailureTrigger env s m p 6 p
  | count (index count : Nat) (g : Global) (word : p=runtimeWord (.cell index))
      (lookup : s.globals[env.countAddress]?=some g) (value : g.val=.int32 (BitVec.ofNat 32 count))
      (bound : 32768+4*index<4294967296) (countFits : count<4294967296) (full : count≤index) :
      FieldFailureTrigger env s m p 4 (BitVec.ofNat 32 index)

/-- Lift an actual body path whose internal locals changed through native addr9. -/
private theorem addr_count_call_failure (env : AddrFailureRuntime) (s : StoreRecord) (caller : Frame)
    (index count : Nat) (g : Global) (instEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (lookup : s.globals[env.countAddress]?=some g) (value : g.val=.int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index<4294967296) (countFits : count<4294967296) (full : count≤index) :
    AbortPath s caller [const32 (runtimeWord (.cell index)),.basic (.call 9)] 4 (BitVec.ofNat 32 index) := by
  let p := runtimeWord (.cell index)
  let entry : Frame := ⟨[.int32 p]++nZeros [.i32],env.inst⟩
  let ready := setLocalFrame entry 1 (.int32 (BitVec.ofNat 32 index))
  obtain ⟨out,hole,path,pending⟩ := addr_cell_count_body_failure env s entry index count g rfl funcs
    rfl (by simp [entry,nZeros]) lookup value bound countFits full
  have call : ReduceTuple (s,caller,[const32 p,.basic (.call 9)])
      (s,caller,[const32 p,.invoke env.addrAddress]) := by
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call (by rw [instEq];exact env.addrBinding)) [const32 p] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 p,.invoke env.addrAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList FieldBody.addr)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32] [.i32]) [.i32] FieldBody.addr)
      [.i32] [.i32] [.int32 p] 1 1 (nZeros [.i32]) env.inst
      (by rw [funcs];exact env.addrClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have before : ReduceTrans (s,caller,[const32 p,.basic (.call 9)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList FieldBody.addr)]]) := .tail (.tail .refl call) invoke
  refine ⟨[.local 1 ready [.label 1 [] out]],.local [] 1 ready (.label [] 1 [] hole []) [],
    before.trans (reduceTrans_native_context path caller 1),?_⟩
  have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 4,.int32 (BitVec.ofNat 32 index)]] := (of_to_val _ _ pending).symm
  rw [source]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 4,.int32 (BitVec.ofNat 32 index)]
    (.local [] 1 ready (.label [] 1 [] hole []) []))

private theorem field_call_from_addr (env : FieldFailureRuntime) (s : StoreRecord) (caller : Frame)
    (p reason detail : I32) (shortOffset wordOffset index address : Nat) (body : Wasm.Expr)
    (instEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32] [.i32]) [.i32] body))
    (bodyEq : body=fieldCode shortOffset wordOffset)
    (addressFailure : ∀ f : Frame, f.inst=env.inst → AbortPath s f [const32 p,.basic (.call 9)] reason detail) :
    AbortPath s caller [const32 p,.basic (.call index)] reason detail := by
  let entry : Frame := ⟨[.int32 p]++nZeros [.i32],env.inst⟩
  let suffix := toEList ((fieldCode shortOffset wordOffset).drop 2)
  have get : ReduceTuple (s,entry,toEList body) (s,entry,[const32 p,.basic (.call 9)]++suffix) := by
    rw [bodyEq]
    exact reduce_append (Reduce.getLocal (s := s) (f := entry) (j := 0) (v := .int32 p) rfl) ([.basic (.call 9)]++suffix)
  obtain ⟨out,hole,path,pending⟩ := (addressFailure entry rfl).append suffix
  have before : ReduceTrans (s,entry,toEList body) (s,entry,[const32 p,.basic (.call 9)]++suffix) := .tail .refl get
  have failed : AbortPath s entry (toEList body) reason detail :=
    ⟨out,hole,before.trans path,pending⟩
  simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
    call_native_abort_path s caller env.inst index address [.i32] [.i32] [.i32] body [.int32 p]
      reason detail (by rw [instEq];exact binding) (by rw [funcs];exact closure) rfl failed

/-- Every concrete addr9 trigger propagates through actual native9, CAR10 and CDR11.
Both stored halfword validations execute before either field caller can return;
count/index locals, all suspended suffixes and exact reason/detail are retained. -/
theorem field_calls_failure (env : FieldFailureRuntime) (s : StoreRecord) (caller : Frame)
    (m : Memory) (p reason detail : I32) (instEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (trigger : FieldFailureTrigger env s m p reason detail) :
    ∀ index : Nat, index=9 ∨ index=10 ∨ index=11 →
      AbortPath s caller [const32 p,.basic (.call index)] reason detail := by
  have addressFailure : ∀ f : Frame, f.inst=env.inst → AbortPath s f [const32 p,.basic (.call 9)] reason detail := by
    intro f same
    cases trigger with
    | span atom outside =>
      have body := addr_atom_body_failure_abort s ⟨[.int32 p]++nZeros [.i32],env.inst⟩ p env.requireAddress
        env.abortAddress rfl atom outside env.requireBinding (by rw [funcs];exact env.requireClosure)
        env.abortBinding (by rw [funcs];exact env.abortClosure)
      simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
        call_native_abort_path s f env.inst 9 env.addrAddress [.i32] [.i32] [.i32] FieldBody.addr [.int32 p] 5 p
          (by rw [same];exact env.addrBinding) (by rw [funcs];exact env.addrClosure) rfl body
    | first room memory capacity notAtom unaligned =>
      have body := addr_first_field_body_failure env.toAddrFailureRuntime s ⟨[.int32 p]++nZeros [.i32],env.inst⟩
        m p rfl funcs rfl room env.memoryBinding memory capacity notAtom unaligned
      simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
        call_native_abort_path s f env.inst 9 env.addrAddress [.i32] [.i32] [.i32] FieldBody.addr [.int32 p]
          6 (halfAt m p.toNat) (by rw [same];exact env.addrBinding) (by rw [funcs];exact env.addrClosure) rfl body
    | second room memory capacity validHead notAtom unaligned =>
      have body := addr_second_field_body_failure env.toAddrFailureRuntime s ⟨[.int32 p]++nZeros [.i32],env.inst⟩
        m p rfl funcs rfl room env.memoryBinding memory capacity validHead notAtom unaligned
      simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
        call_native_abort_path s f env.inst 9 env.addrAddress [.i32] [.i32] [.i32] FieldBody.addr [.int32 p]
          6 (halfAt m (p.toNat+2)) (by rw [same];exact env.addrBinding) (by rw [funcs];exact env.addrClosure) rfl body
    | unaligned notAtom unaligned =>
      have body := addr_unaligned_body_failure env.toAddrFailureRuntime s ⟨[.int32 p]++nZeros [.i32],env.inst⟩
        p rfl funcs rfl notAtom unaligned
      simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
        call_native_abort_path s f env.inst 9 env.addrAddress [.i32] [.i32] [.i32] FieldBody.addr [.int32 p]
          6 p (by rw [same];exact env.addrBinding) (by rw [funcs];exact env.addrClosure) rfl body
    | count index count g word lookup value bound countFits full =>
      rw [word]
      exact addr_count_call_failure env.toAddrFailureRuntime s f index count g same funcs lookup value bound countFits full
  intro index selected
  rcases selected with h|h|h
  · subst index;exact addressFailure caller instEq
  · subst index;exact field_call_from_addr env s caller p reason detail 0 0 10 env.carAddress FieldBody.car
      instEq funcs env.carBinding env.carClosure car_field_exact addressFailure
  · subst index;exact field_call_from_addr env s caller p reason detail 2 4 11 env.cdrAddress FieldBody.cdr
      instEq funcs env.cdrBinding env.cdrClosure cdr_field_exact addressFailure

/-- All three full native calls reach an actual BrowserRun terminal with the exact
abort reason/detail, whole store, caller and host world unchanged. There is no
normal resumption; no run/certificate/future failure is an input. -/
theorem field_calls_terminal (env : FieldFailureRuntime) (s : StoreRecord) (caller : Frame)
    (m : Memory) (p reason detail : I32) (instEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (trigger : FieldFailureTrigger env s m p reason detail) (index : Nat)
    (selected : index=9 ∨ index=10 ∨ index=11) (b : HostBindings) (world : HostWorld) :
    ∃ actions out hole, BrowserRun b actions ⟨s,caller,[const32 p,.basic (.call index)],world⟩ ⟨s,caller,out,world⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 reason,.int32 detail] hole) ∧
      ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final → later=[] ∧ final=⟨s,caller,out,world⟩ := by
  obtain ⟨out,hole,path,pending⟩ := field_calls_failure env s caller m p reason detail instEq funcs trigger index selected
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans path b world
  exact ⟨actions,out,hole,run,pending,fun later final run =>
    browser_abort_terminal b s caller world out reason detail hole pending run⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.field_calls_failure
#print axioms SectorLisp.WasmBridge.field_calls_terminal
