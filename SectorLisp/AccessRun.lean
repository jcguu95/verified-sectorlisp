import SectorLisp.AccessHelpers
import SectorLisp.MeterCoverage

namespace SectorLisp.Word.Traced
open C Metered

/-- Every word rule carries its own chronological access trace and unchanged
allocation meter. Constructors contain operations, never safety postconditions. -/
inductive Run (cfg : Lisp.Builtins) :
    State → Call → State → Int → List Lisp.IoEvent → Meter → List Access → Prop where
  | symbol {st s env result frames accesses} : 0 ≤ s →
      Assoc st.memory s env result frames accesses →
      Run cfg st (.eval s env) st result [] ⟨0, [st.cx], frames + 1⟩ accesses
  | quoted {st e args env value rest} : Fields st.memory e cfg.quoteTag args →
      Fields st.memory args value rest →
      Run cfg st (.eval e env) st value [] (enter (idle st.cx))
        (fieldAccess e cfg.quoteTag args ++ fieldAccess args value rest)
  | conditional {st st1 st2 e args env value result events mark m1 m2 a1 a2} :
      Fields st.memory e cfg.condTag args → st.cx = frontier mark →
      Run cfg st (.evcon args env) st1 value events m1 a1 → Collect mark st1 value st2 result m2 a2 →
      Run cfg st (.eval e env) st2 result events (enter (seq m1 m2))
        (fieldAccess e cfg.condTag args ++ a1 ++ a2)
  | application {st st1 st2 st3 e fn args env values result root ev1 ev2 mark m1 m2 m3 a1 a2 a3} :
      Fields st.memory e fn args → fn ≠ (cfg.quoteTag : Int) → fn ≠ (cfg.condTag : Int) →
      st.cx = frontier mark → Run cfg st (.evlis args env) st1 values ev1 m1 a1 →
      Run cfg st1 (.apply fn values env) st2 result ev2 m2 a2 → Collect mark st2 result st3 root m3 a3 →
      Run cfg st (.eval e env) st3 root (ev1 ++ ev2) (enter (seq m1 (seq m2 m3)))
        (fieldAccess e fn args ++ a1 ++ a2 ++ a3)
  | argumentsNil (st env) : Run cfg st (.evlis 0 env) st 0 [] (enter (idle st.cx)) []
  | argumentsCons {st st1 st2 args e oldTail env value ignored tail values ev1 ev2 m1 m2 a1 a2} :
      Fields st.memory args e oldTail → Run cfg st (.eval e env) st1 value ev1 m1 a1 →
      Fields st1.memory args ignored tail → Run cfg st1 (.evlis tail env) st2 values ev2 m2 a2 →
      Run cfg st (.evlis args env) (alloc st2 value values) (st2.cx - 2) (ev1 ++ ev2)
        (enter (seq m1 (seq m2 (consMeter st2.cx))))
        (fieldAccess args e oldTail ++ a1 ++ fieldAccess args ignored tail ++ a2 ++
          consAccess st2.cx value values)
  | selected {st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest
        ignored result ev1 ev2 m1 m2 a1 a2} :
      Fields st.memory clauses clause rest → Fields st.memory clause test payload →
      Run cfg st (.eval test env) st1 predicate ev1 m1 a1 → predicate ≠ 0 →
      Fields st1.memory clause ignored bodyTail → Fields st1.memory bodyTail body bodyRest →
      Run cfg st1 (.eval body env) st2 result ev2 m2 a2 →
      Run cfg st (.evcon clauses env) st2 result (ev1 ++ ev2) (enter (seq m1 m2))
        (fieldAccess clauses clause rest ++ fieldAccess clause test payload ++ a1 ++
          fieldAccess clause ignored bodyTail ++ fieldAccess bodyTail body bodyRest ++ a2)
  | skipped {st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 m1 m2 a1 a2} :
      Fields st.memory clauses clause rest → Fields st.memory clause test payload →
      Run cfg st (.eval test env) st1 0 ev1 m1 a1 → Fields st1.memory clauses ignored tail →
      Run cfg st1 (.evcon tail env) st2 result ev2 m2 a2 →
      Run cfg st (.evcon clauses env) st2 result (ev1 ++ ev2) (enter (seq m1 m2))
        (fieldAccess clauses clause rest ++ fieldAccess clause test payload ++ a1 ++
          fieldAccess clauses ignored tail ++ a2)
  | anonymous {st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events
        m1 m2 a1 a2} :
      Fields st.memory fn tag fnTail → Fields st.memory fnTail params bodyTail →
      Fields st.memory bodyTail body rest → Pairlis st params args env st1 extended m1 a1 →
      Run cfg st1 (.eval body extended) st2 result events m2 a2 →
      Run cfg st (.apply fn args env) st2 result events (enter (seq m1 m2))
        (fieldAccess fn tag fnTail ++ fieldAccess fnTail params bodyTail ++
          fieldAccess bodyTail body rest ++ a1 ++ a2)
  | resolve {st st1 st2 s args env fn result ev1 ev2 m1 m2 a1 a2} : (cfg.resolveAbove : Int) < s →
      Run cfg st (.eval s env) st1 fn ev1 m1 a1 → Run cfg st1 (.apply fn args env) st2 result ev2 m2 a2 →
      Run cfg st (.apply s args env) st2 result (ev1 ++ ev2) (enter (seq m1 m2)) (a1 ++ a2)
  | eq {st args env p tail q rest} : Fields st.memory args p tail → Fields st.memory tail q rest →
      Run cfg st (.apply cfg.eqTag args env) st (if p = q then (cfg.truth : Int) else 0) []
        (enter (idle st.cx)) (fieldAccess args p tail ++ fieldAccess tail q rest)
  | cons {st args env p tail q rest} : Fields st.memory args p tail → Fields st.memory tail q rest →
      Run cfg st (.apply cfg.consTag args env) (alloc st p q) (st.cx - 2) []
        (enter (consMeter st.cx))
        (fieldAccess args p tail ++ fieldAccess tail q rest ++ consAccess st.cx p q)
  | atom {st args env p rest} : Fields st.memory args p rest →
      Run cfg st (.apply cfg.atomTag args env) st (if p < 0 then 0 else (cfg.truth : Int)) []
        (enter (idle st.cx)) (fieldAccess args p rest)
  | car {st args env p rest x y} : Fields st.memory args p rest → Fields st.memory p x y →
      Run cfg st (.apply cfg.carTag args env) st x [] (enter (idle st.cx))
        (fieldAccess args p rest ++ fieldAccess p x y)
  | cdr {st args env p rest x y} : Fields st.memory args p rest → Fields st.memory p x y →
      Run cfg st (.apply cfg.cdrTag args env) st y [] (enter (idle st.cx))
        (fieldAccess args p rest ++ fieldAccess p x y)
  | readObject {st st1 args env value result meter accesses} : Lisp.ReadableValue value →
      BuildTree st value st1 result meter accesses →
      Run cfg st (.apply cfg.readTag args env) st1 result [.readObject value] (enter meter) accesses
  | printObject {st args env p rest value accesses} : Fields st.memory args p rest →
      ReadTree st.memory p value accesses →
      Run cfg st (.apply cfg.printTag args env) st 0 [.printObject value] (enter (idle st.cx))
        (fieldAccess args p rest ++ accesses)
  | printLine (st env) : Run cfg st (.apply cfg.printTag 0 env) st 0 [.newline] (enter (idle st.cx)) []

/-- Erasure keeps the same meter, execution endpoints and raw pointer EQ. -/
theorem run_erases {cfg st call st' result events meter accesses}
    (run : Run cfg st call st' result events meter accesses) :
    Metered.Run cfg st call st' result events meter := by
  induction run with
  | symbol positive lookup => exact .symbol positive (assoc_erases lookup)
  | quoted fields args => exact .quoted fields args
  | conditional fields mark condition collected ih => exact .conditional fields mark ih (collect_erases collected)
  | application fields nq nc mark arguments applied collected iha ihp =>
    exact .application fields nq nc mark iha ihp (collect_erases collected)
  | argumentsNil st env => exact .argumentsNil st env
  | argumentsCons fields head tail remaining ihh iht => exact .argumentsCons fields ihh tail iht
  | selected fields testFields tested positive afterTest bodyFields chosen iht ihb =>
    exact .selected fields testFields iht positive afterTest bodyFields ihb
  | skipped fields testFields tested afterTest remaining iht ihr =>
    exact .skipped fields testFields iht afterTest ihr
  | anonymous fields paramsFields bodyFields paired evaluated ih =>
    exact .anonymous fields paramsFields bodyFields (pairlis_erases paired) ih
  | resolve above evaluated applied ihe iha => exact .resolve above ihe iha
  | eq fields tail => exact .eq fields tail
  | cons fields tail => exact .cons fields tail
  | atom fields => exact .atom fields
  | car fields pair => exact .car fields pair
  | cdr fields pair => exact .cdr fields pair
  | readObject readable built => exact .readObject readable (buildTree_erases built)
  | printObject fields tree => exact .printObject fields (readTree_erases tree)
  | printLine st env => exact .printLine st env

/-- Coverage instruments each metered derivation without choosing another charge
or assuming a trace-level safety result. Both Pairlis orders remain covered. -/
theorem run_covered {cfg st call st' result events meter}
    (run : Metered.Run cfg st call st' result events meter) :
    ∃ accesses, Run cfg st call st' result events meter accesses := by
  induction run with
  | symbol positive lookup =>
    obtain ⟨accesses, lookup'⟩ := assoc_covered lookup
    exact ⟨_, .symbol positive lookup'⟩
  | quoted fields args => exact ⟨_, .quoted fields args⟩
  | conditional fields mark condition collected ih =>
    obtain ⟨a1, condition'⟩ := ih
    obtain ⟨a2, collected'⟩ := collect_covered collected
    exact ⟨_, .conditional fields mark condition' collected'⟩
  | application fields nq nc mark arguments applied collected iha ihp =>
    obtain ⟨a1, arguments'⟩ := iha
    obtain ⟨a2, applied'⟩ := ihp
    obtain ⟨a3, collected'⟩ := collect_covered collected
    exact ⟨_, .application fields nq nc mark arguments' applied' collected'⟩
  | argumentsNil st env => exact ⟨_, .argumentsNil st env⟩
  | argumentsCons fields head tail remaining ihh iht =>
    obtain ⟨a1, head'⟩ := ihh
    obtain ⟨a2, remaining'⟩ := iht
    exact ⟨_, .argumentsCons fields head' tail remaining'⟩
  | selected fields testFields tested positive afterTest bodyFields chosen iht ihb =>
    obtain ⟨a1, tested'⟩ := iht
    obtain ⟨a2, chosen'⟩ := ihb
    exact ⟨_, .selected fields testFields tested' positive afterTest bodyFields chosen'⟩
  | skipped fields testFields tested afterTest remaining iht ihr =>
    obtain ⟨a1, tested'⟩ := iht
    obtain ⟨a2, remaining'⟩ := ihr
    exact ⟨_, .skipped fields testFields tested' afterTest remaining'⟩
  | anonymous fields paramsFields bodyFields paired evaluated ih =>
    obtain ⟨a1, paired'⟩ := pairlis_covered paired
    obtain ⟨a2, evaluated'⟩ := ih
    exact ⟨_, .anonymous fields paramsFields bodyFields paired' evaluated'⟩
  | resolve above evaluated applied ihe iha =>
    obtain ⟨a1, evaluated'⟩ := ihe
    obtain ⟨a2, applied'⟩ := iha
    exact ⟨_, .resolve above evaluated' applied'⟩
  | eq fields tail => exact ⟨_, .eq fields tail⟩
  | cons fields tail => exact ⟨_, .cons fields tail⟩
  | atom fields => exact ⟨_, .atom fields⟩
  | car fields pair => exact ⟨_, .car fields pair⟩
  | cdr fields pair => exact ⟨_, .cdr fields pair⟩
  | readObject readable built =>
    obtain ⟨accesses, built'⟩ := buildTree_covered built
    exact ⟨_, .readObject readable built'⟩
  | printObject fields tree =>
    obtain ⟨accesses, tree'⟩ := readTree_covered tree
    exact ⟨_, .printObject fields tree'⟩
  | printLine st env => exact ⟨_, .printLine st env⟩

theorem executes_covered {cfg st call st' result events}
    (run : Executes cfg st call st' result events) :
    ∃ meter accesses, Run cfg st call st' result events meter accesses := by
  obtain ⟨meter, metered⟩ := Metered.executes_covered run
  obtain ⟨accesses, traced⟩ := run_covered metered
  exact ⟨meter, accesses, traced⟩

end SectorLisp.Word.Traced

#print axioms SectorLisp.Word.Traced.run_erases
#print axioms SectorLisp.Word.Traced.run_covered
#print axioms SectorLisp.Word.Traced.executes_covered
