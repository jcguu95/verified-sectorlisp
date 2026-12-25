import SectorLisp.WordMemory

namespace SectorLisp.Word
open C

/-- Object input allocation; parsing and interning are separate obligations. -/
inductive BuildTree : State → Value → State → Int → Prop where
  | atom (st s) : BuildTree st (.atom s) st (s : Int)
  | cons {st st1 st2 x y p q} : BuildTree st x st1 p → BuildTree st1 y st2 q →
      BuildTree st (.cons x y) (alloc st2 p q) (st2.cx - 2)

inductive Assoc (m : Memory) (x : Int) : Int → Int → Prop where
  | nil : Assoc m x 0 0
  | hit {env binding tail value} : Fields m env binding tail →
      Fields m binding x value → Assoc m x env value
  | miss {env binding tail key value result} : Fields m env binding tail →
      Fields m binding key value → x ≠ key → Assoc m x tail result → Assoc m x env result

/-- Both allocation orders of the nested C Cons calls, with integer roots. -/
inductive Pairlis : State → Int → Int → Int → State → Int → Prop where
  | nil (st args env) : Pairlis st 0 args env st env
  | bindingFirst {st st1 st2 params args env p ps q qs tail} :
      Fields st.memory params p ps → Fields st.memory args q qs →
      st1 = alloc st p q → Pairlis st1 ps qs env st2 tail →
      Pairlis st params args env (alloc st2 (st.cx - 2) tail) (st2.cx - 2)
  | tailFirst {st st1 params args env p ps q qs tail} :
      Fields st.memory params p ps → Fields st.memory args q qs →
      Pairlis st ps qs env st1 tail →
      Pairlis st params args env
        (alloc (alloc st1 p q) (st1.cx - 2) tail) (st1.cx - 4)

mutual
  /-- Successful finite signed-word Eval executions. No constructor assumes a
  language derivation, heap validity, representation or a refinement result. -/
  inductive Eval (cfg : Lisp.Builtins) : State → Int → Int → State → Int → List Lisp.IoEvent → Prop where
    | symbol {st s env result} : 0 ≤ s → Assoc st.memory s env result →
        Eval cfg st s env st result []
    | quoted {st e args env value rest} : Fields st.memory e cfg.quoteTag args →
        Fields st.memory args value rest → Eval cfg st e env st value []
    | conditional {st st1 st2 e args env value result events mark} :
        Fields st.memory e cfg.condTag args → st.cx = frontier mark →
        Evcon cfg st args env st1 value events → Collect mark st1 value st2 result →
        Eval cfg st e env st2 result events
    | application {st st1 st2 st3 e fn args env values result root ev1 ev2 mark} :
        Fields st.memory e fn args → fn ≠ (cfg.quoteTag : Int) → fn ≠ (cfg.condTag : Int) →
        st.cx = frontier mark → Evlis cfg st args env st1 values ev1 →
        Apply cfg st1 fn values env st2 result ev2 → Collect mark st2 result st3 root →
        Eval cfg st e env st3 root (ev1 ++ ev2)

  inductive Evlis (cfg : Lisp.Builtins) : State → Int → Int → State → Int → List Lisp.IoEvent → Prop where
    | nil (st env) : Evlis cfg st 0 env st 0 []
    | cons {st st1 st2 args e oldTail env value ignored tail values ev1 ev2} :
        Fields st.memory args e oldTail → Eval cfg st e env st1 value ev1 →
        Fields st1.memory args ignored tail → Evlis cfg st1 tail env st2 values ev2 →
        Evlis cfg st args env (alloc st2 value values) (st2.cx - 2) (ev1 ++ ev2)

  inductive Evcon (cfg : Lisp.Builtins) : State → Int → Int → State → Int → List Lisp.IoEvent → Prop where
    | selected {st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest
        ignored result ev1 ev2} :
        Fields st.memory clauses clause rest → Fields st.memory clause test payload →
        Eval cfg st test env st1 predicate ev1 → predicate ≠ 0 →
        Fields st1.memory clause ignored bodyTail →
        Fields st1.memory bodyTail body bodyRest → Eval cfg st1 body env st2 result ev2 →
        Evcon cfg st clauses env st2 result (ev1 ++ ev2)
    | skipped {st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2} :
        Fields st.memory clauses clause rest → Fields st.memory clause test payload →
        Eval cfg st test env st1 0 ev1 → Fields st1.memory clauses ignored tail →
        Evcon cfg st1 tail env st2 result ev2 → Evcon cfg st clauses env st2 result (ev1 ++ ev2)

  inductive Apply (cfg : Lisp.Builtins) : State → Int → Int → Int → State → Int → List Lisp.IoEvent → Prop where
    | anonymous {st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events} :
        Fields st.memory fn tag fnTail → Fields st.memory fnTail params bodyTail →
        Fields st.memory bodyTail body rest → Pairlis st params args env st1 extended →
        Eval cfg st1 body extended st2 result events → Apply cfg st fn args env st2 result events
    | resolve {st st1 st2 s args env fn result ev1 ev2} : (cfg.resolveAbove : Int) < s →
        Eval cfg st s env st1 fn ev1 → Apply cfg st1 fn args env st2 result ev2 →
        Apply cfg st s args env st2 result (ev1 ++ ev2)
    | eq {st args env p tail q rest} : Fields st.memory args p tail →
        Fields st.memory tail q rest →
        Apply cfg st cfg.eqTag args env st (if p = q then (cfg.truth : Int) else 0) []
    | cons {st args env p tail q rest} : Fields st.memory args p tail →
        Fields st.memory tail q rest →
        Apply cfg st cfg.consTag args env (alloc st p q) (st.cx - 2) []
    | atom {st args env p rest} : Fields st.memory args p rest →
        Apply cfg st cfg.atomTag args env st (if p < 0 then 0 else (cfg.truth : Int)) []
    | car {st args env p rest x y} : Fields st.memory args p rest →
        Fields st.memory p x y → Apply cfg st cfg.carTag args env st x []
    | cdr {st args env p rest x y} : Fields st.memory args p rest →
        Fields st.memory p x y → Apply cfg st cfg.cdrTag args env st y []
    | readObject {st st1 args env value result} : Lisp.ReadableValue value →
        BuildTree st value st1 result →
        Apply cfg st cfg.readTag args env st1 result [.readObject value]
    | printObject {st args env p rest value} : Fields st.memory args p rest →
        CRepresents st.memory p value →
        Apply cfg st cfg.printTag args env st 0 [.printObject value]
    | printLine (st env) : Apply cfg st cfg.printTag 0 env st 0 [.newline]
end

theorem eq_result (cfg : Lisp.Builtins) (p q : Ptr) :
    (if encodePtr p = encodePtr q then (cfg.truth : Int) else 0) =
      encodePtr (Lisp.eqResult cfg p q) := (Lisp.eqResult_word cfg p q).symm

theorem atom_result (cfg : Lisp.Builtins) (p : Ptr) :
    (if encodePtr p < 0 then 0 else (cfg.truth : Int)) =
      encodePtr (Lisp.atomResult cfg p) := by
  cases p with
  | atom s =>
    have nonnegative : ¬ (s : Int) < 0 := by omega
    simp [encodePtr, Lisp.atomResult, nonnegative]
  | cell a => simp [encodePtr, Lisp.atomResult, cellAddress_negative a]

end SectorLisp.Word

#print axioms SectorLisp.Word.eq_result
#print axioms SectorLisp.Word.atom_result
