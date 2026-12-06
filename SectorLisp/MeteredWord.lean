import SectorLisp.AllocationMeter

namespace SectorLisp.Word.Metered
open C

inductive Call where
  | eval (expression environment : Int)
  | evlis (arguments environment : Int)
  | evcon (clauses environment : Int)
  | apply (function arguments environment : Int)

def Executes (cfg : Lisp.Builtins) (st : State) : Call → State → Int → List Lisp.IoEvent → Prop
  | .eval e env => Word.Eval cfg st e env
  | .evlis args env => Word.Evlis cfg st args env
  | .evcon clauses env => Word.Evcon cfg st clauses env
  | .apply fn args env => Word.Apply cfg st fn args env

/-- Metered helpers retain the concrete loads and exact allocation identities. -/
inductive BuildTree : State → Value → State → Int → Meter → Prop where
  | atom (st s) : BuildTree st (.atom s) st (s : Int) (enter (idle st.cx))
  | cons {st st1 st2 x y p q mp mq} : BuildTree st x st1 p mp → BuildTree st1 y st2 q mq →
      BuildTree st (.cons x y) (alloc st2 p q) (st2.cx - 2)
        (enter (seq mp (seq mq (consMeter st2.cx))))

inductive Assoc (m : Memory) (x : Int) : Int → Int → Nat → Prop where
  | nil : Assoc m x 0 0 1
  | hit {env binding tail value} : Fields m env binding tail → Fields m binding x value →
      Assoc m x env value 2
  | miss {env binding tail key value result frames} : Fields m env binding tail →
      Fields m binding key value → x ≠ key → Assoc m x tail result frames →
      Assoc m x env result (frames + 1)

inductive Pairlis : State → Int → Int → Int → State → Int → Meter → Prop where
  | nil (st args env) : Pairlis st 0 args env st env (enter (idle st.cx))
  | bindingFirst {st st1 st2 params args env p ps q qs tail meter} :
      Fields st.memory params p ps → Fields st.memory args q qs → st1 = alloc st p q →
      Pairlis st1 ps qs env st2 tail meter →
      Pairlis st params args env (alloc st2 (st.cx - 2) tail) (st2.cx - 2)
        (enter (seq (consMeter st.cx) (seq meter (consMeter st2.cx))))
  | tailFirst {st st1 params args env p ps q qs tail meter} :
      Fields st.memory params p ps → Fields st.memory args q qs →
      Pairlis st ps qs env st1 tail meter →
      Pairlis st params args env (alloc (alloc st1 p q) (st1.cx - 2) tail) (st1.cx - 4)
        (enter (seq meter (seq (consMeter st1.cx) (consMeter (st1.cx - 2)))))

/-- The same actual collector and move as Word.Collect. Its count is derived
from the scratch counter; the meter includes the physical scratch frontier. -/
inductive Collect (mark : Nat) : State → Int → State → Int → Meter → Prop where
  | run {st x out events peak} {count : Nat} :
      GcRun mark (frontier mark - st.cx) st.memory st.cx x out events peak →
      out.cx = st.cx - 2 * (count : Int) →
      Collect mark st x
        ⟨(move (2 * count) out.memory (frontier mark) st.cx).memory,
          frontier mark - 2 * (count : Int)⟩ out.root
        (collectMeter st.cx out.cx (frontier mark) count peak)

/-- Instrumented finite word executions. No constructor assumes heap validity,
resource safety, a Lisp result, or an evaluator correctness postcondition.
A single typed call tag expresses the mutually recursive control graph. -/
inductive Run (cfg : Lisp.Builtins) : State → Call → State → Int → List Lisp.IoEvent → Meter → Prop where
  | symbol {st s env result frames} : 0 ≤ s → Assoc st.memory s env result frames →
      Run cfg st (.eval s env) st result [] ⟨0, [st.cx], frames + 1⟩
  | quoted {st e args env value rest} : Fields st.memory e cfg.quoteTag args →
      Fields st.memory args value rest →
      Run cfg st (.eval e env) st value [] (enter (idle st.cx))
  | conditional {st st1 st2 e args env value result events mark m1 m2} :
      Fields st.memory e cfg.condTag args → st.cx = frontier mark →
      Run cfg st (.evcon args env) st1 value events m1 → Collect mark st1 value st2 result m2 →
      Run cfg st (.eval e env) st2 result events (enter (seq m1 m2))
  | application {st st1 st2 st3 e fn args env values result root ev1 ev2 mark m1 m2 m3} :
      Fields st.memory e fn args → fn ≠ (cfg.quoteTag : Int) → fn ≠ (cfg.condTag : Int) →
      st.cx = frontier mark → Run cfg st (.evlis args env) st1 values ev1 m1 →
      Run cfg st1 (.apply fn values env) st2 result ev2 m2 → Collect mark st2 result st3 root m3 →
      Run cfg st (.eval e env) st3 root (ev1 ++ ev2) (enter (seq m1 (seq m2 m3)))
  | argumentsNil (st env) : Run cfg st (.evlis 0 env) st 0 [] (enter (idle st.cx))
  | argumentsCons {st st1 st2 args e oldTail env value ignored tail values ev1 ev2 m1 m2} :
      Fields st.memory args e oldTail → Run cfg st (.eval e env) st1 value ev1 m1 →
      Fields st1.memory args ignored tail → Run cfg st1 (.evlis tail env) st2 values ev2 m2 →
      Run cfg st (.evlis args env) (alloc st2 value values) (st2.cx - 2) (ev1 ++ ev2)
        (enter (seq m1 (seq m2 (consMeter st2.cx))))
  | selected {st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest
        ignored result ev1 ev2 m1 m2} :
      Fields st.memory clauses clause rest → Fields st.memory clause test payload →
      Run cfg st (.eval test env) st1 predicate ev1 m1 → predicate ≠ 0 →
      Fields st1.memory clause ignored bodyTail → Fields st1.memory bodyTail body bodyRest →
      Run cfg st1 (.eval body env) st2 result ev2 m2 →
      Run cfg st (.evcon clauses env) st2 result (ev1 ++ ev2) (enter (seq m1 m2))
  | skipped {st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 m1 m2} :
      Fields st.memory clauses clause rest → Fields st.memory clause test payload →
      Run cfg st (.eval test env) st1 0 ev1 m1 → Fields st1.memory clauses ignored tail →
      Run cfg st1 (.evcon tail env) st2 result ev2 m2 →
      Run cfg st (.evcon clauses env) st2 result (ev1 ++ ev2) (enter (seq m1 m2))
  | anonymous {st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events m1 m2} :
      Fields st.memory fn tag fnTail → Fields st.memory fnTail params bodyTail →
      Fields st.memory bodyTail body rest → Pairlis st params args env st1 extended m1 →
      Run cfg st1 (.eval body extended) st2 result events m2 →
      Run cfg st (.apply fn args env) st2 result events (enter (seq m1 m2))
  | resolve {st st1 st2 s args env fn result ev1 ev2 m1 m2} : (cfg.resolveAbove : Int) < s →
      Run cfg st (.eval s env) st1 fn ev1 m1 → Run cfg st1 (.apply fn args env) st2 result ev2 m2 →
      Run cfg st (.apply s args env) st2 result (ev1 ++ ev2) (enter (seq m1 m2))
  | eq {st args env p tail q rest} : Fields st.memory args p tail → Fields st.memory tail q rest →
      Run cfg st (.apply cfg.eqTag args env) st (if p = q then (cfg.truth : Int) else 0) []
        (enter (idle st.cx))
  | cons {st args env p tail q rest} : Fields st.memory args p tail → Fields st.memory tail q rest →
      Run cfg st (.apply cfg.consTag args env) (alloc st p q) (st.cx - 2) []
        (enter (consMeter st.cx))
  | atom {st args env p rest} : Fields st.memory args p rest →
      Run cfg st (.apply cfg.atomTag args env) st (if p < 0 then 0 else (cfg.truth : Int)) []
        (enter (idle st.cx))
  | car {st args env p rest x y} : Fields st.memory args p rest → Fields st.memory p x y →
      Run cfg st (.apply cfg.carTag args env) st x [] (enter (idle st.cx))
  | cdr {st args env p rest x y} : Fields st.memory args p rest → Fields st.memory p x y →
      Run cfg st (.apply cfg.cdrTag args env) st y [] (enter (idle st.cx))
  | readObject {st st1 args env value result meter} : Lisp.ReadableValue value →
      BuildTree st value st1 result meter →
      Run cfg st (.apply cfg.readTag args env) st1 result [.readObject value] (enter meter)
  | printObject {st args env p rest value} : Fields st.memory args p rest →
      CRepresents st.memory p value →
      Run cfg st (.apply cfg.printTag args env) st 0 [.printObject value] (enter (idle st.cx))
  | printLine (st env) :
      Run cfg st (.apply cfg.printTag 0 env) st 0 [.newline] (enter (idle st.cx))

theorem buildTree_erases {st v st' p meter} (run : BuildTree st v st' p meter) :
    Word.BuildTree st v st' p := by
  induction run with
  | atom st s => exact .atom st s
  | cons hp hq ihp ihq => exact .cons ihp ihq

theorem assoc_erases {m x env result frames} (run : Assoc m x env result frames) :
    Word.Assoc m x env result := by
  induction run with
  | nil => exact .nil
  | hit fields binding => exact .hit fields binding
  | miss fields binding different rest ih => exact .miss fields binding different ih

theorem pairlis_erases {st params args env st' result meter}
    (run : Pairlis st params args env st' result meter) : Word.Pairlis st params args env st' result := by
  induction run with
  | nil st args env => exact .nil st args env
  | bindingFirst fp fq allocated rest ih => exact .bindingFirst fp fq allocated ih
  | tailFirst fp fq rest ih => exact .tailFirst fp fq ih

theorem collect_erases {mark st x st' result meter} (run : Collect mark st x st' result meter) :
    Word.Collect mark st x st' result := by
  cases run with
  | run gc counter => exact .run gc counter

/-- Erasure preserves every current-memory operation, exact result identity,
collection count and I/O observation of the existing word evaluator. -/
theorem run_erases {cfg st call st' result events meter}
    (run : Run cfg st call st' result events meter) : Executes cfg st call st' result events := by
  induction run with
  | symbol positive lookup => exact Word.Eval.symbol positive (assoc_erases lookup)
  | quoted fields args => exact Word.Eval.quoted fields args
  | conditional fields mark condition collected ih =>
      exact Word.Eval.conditional fields mark ih (collect_erases collected)
  | application fields nq nc mark arguments applied collected iha ihp =>
      exact Word.Eval.application fields nq nc mark iha ihp (collect_erases collected)
  | argumentsNil st env => exact Word.Evlis.nil st env
  | argumentsCons fields head tail remaining ihh iht => exact Word.Evlis.cons fields ihh tail iht
  | selected fields testFields tested positive afterTest bodyFields chosen iht ihb =>
      exact Word.Evcon.selected fields testFields iht positive afterTest bodyFields ihb
  | skipped fields testFields tested afterTest remaining iht ihr =>
      exact Word.Evcon.skipped fields testFields iht afterTest ihr
  | anonymous fields paramsFields bodyFields paired evaluated ih =>
      exact Word.Apply.anonymous fields paramsFields bodyFields (pairlis_erases paired) ih
  | resolve above evaluated applied ihe iha => exact Word.Apply.resolve above ihe iha
  | eq fields tail => exact Word.Apply.eq fields tail
  | cons fields tail => exact Word.Apply.cons fields tail
  | atom fields => exact Word.Apply.atom fields
  | car fields pair => exact Word.Apply.car fields pair
  | cdr fields pair => exact Word.Apply.cdr fields pair
  | readObject readable built => exact Word.Apply.readObject readable (buildTree_erases built)
  | printObject fields tree => exact Word.Apply.printObject fields tree
  | printLine st env => exact Word.Apply.printLine st env

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.buildTree_erases
#print axioms SectorLisp.Word.Metered.assoc_erases
#print axioms SectorLisp.Word.Metered.pairlis_erases
#print axioms SectorLisp.Word.Metered.collect_erases
#print axioms SectorLisp.Word.Metered.run_erases
