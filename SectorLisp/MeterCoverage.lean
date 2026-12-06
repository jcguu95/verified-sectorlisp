import SectorLisp.MeteredWord

namespace SectorLisp.Word.Metered

theorem buildTree_covered {st v st' result} (run : Word.BuildTree st v st' result) :
    ∃ meter, BuildTree st v st' result meter := by
  induction run with
  | atom st s => exact ⟨_, .atom st s⟩
  | cons hp hq ihp ihq =>
    obtain ⟨mp, hp'⟩ := ihp
    obtain ⟨mq, hq'⟩ := ihq
    exact ⟨_, .cons hp' hq'⟩

theorem assoc_covered {m x env result} (run : Word.Assoc m x env result) :
    ∃ frames, Assoc m x env result frames := by
  induction run with
  | nil => exact ⟨_, .nil⟩
  | hit fields binding => exact ⟨_, .hit fields binding⟩
  | miss fields binding different rest ih =>
    obtain ⟨frames, rest'⟩ := ih
    exact ⟨_, .miss fields binding different rest'⟩

theorem pairlis_covered {st params args env st' result}
    (run : Word.Pairlis st params args env st' result) :
    ∃ meter, Pairlis st params args env st' result meter := by
  induction run with
  | nil st args env => exact ⟨_, .nil st args env⟩
  | bindingFirst fp fq allocated rest ih =>
    obtain ⟨meter, rest'⟩ := ih
    exact ⟨_, .bindingFirst fp fq allocated rest'⟩
  | tailFirst fp fq rest ih =>
    obtain ⟨meter, rest'⟩ := ih
    exact ⟨_, .tailFirst fp fq rest'⟩

theorem collect_covered {mark st x st' result} (run : Word.Collect mark st x st' result) :
    ∃ meter, Collect mark st x st' result meter := by
  cases run with
  | run gc counter => exact ⟨_, .run gc counter⟩

macro "coverage_branches" : tactic => `(tactic| (
  next =>
    intro st s env result positive lookup
    obtain ⟨frames, lookup'⟩ := assoc_covered lookup
    exact ⟨_, Run.symbol positive lookup'⟩
  next =>
    intro st e args env value rest fields argsFields
    exact ⟨_, Run.quoted fields argsFields⟩
  next =>
    intro st st1 st2 e args env value result events mark fields saved condition collected ih
    obtain ⟨m1, condition'⟩ := ih
    obtain ⟨m2, collected'⟩ := collect_covered collected
    exact ⟨_, Run.conditional fields saved condition' collected'⟩
  next =>
    intro st st1 st2 st3 e fn args env values result root ev1 ev2 mark fields nq nc saved
      arguments applied collected iha ihp
    obtain ⟨m1, arguments'⟩ := iha
    obtain ⟨m2, applied'⟩ := ihp
    obtain ⟨m3, collected'⟩ := collect_covered collected
    exact ⟨_, Run.application fields nq nc saved arguments' applied' collected'⟩
  next =>
    intro st env
    exact ⟨_, Run.argumentsNil st env⟩
  next =>
    intro st st1 st2 args e oldTail env value ignored tail values ev1 ev2 fields head tailFields
      remaining ihh iht
    obtain ⟨m1, head'⟩ := ihh
    obtain ⟨m2, remaining'⟩ := iht
    exact ⟨_, Run.argumentsCons fields head' tailFields remaining'⟩
  next =>
    intro st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest ignored
      result ev1 ev2 fields testFields tested positive afterTest bodyFields chosen iht ihb
    obtain ⟨m1, tested'⟩ := iht
    obtain ⟨m2, chosen'⟩ := ihb
    exact ⟨_, Run.selected fields testFields tested' positive afterTest bodyFields chosen'⟩
  next =>
    intro st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 fields
      testFields tested afterTest remaining iht ihr
    obtain ⟨m1, tested'⟩ := iht
    obtain ⟨m2, remaining'⟩ := ihr
    exact ⟨_, Run.skipped fields testFields tested' afterTest remaining'⟩
  next =>
    intro st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events
      fields paramsFields bodyFields paired evaluated ih
    obtain ⟨m1, paired'⟩ := pairlis_covered paired
    obtain ⟨m2, evaluated'⟩ := ih
    exact ⟨_, Run.anonymous fields paramsFields bodyFields paired' evaluated'⟩
  next =>
    intro st st1 st2 s args env fn result ev1 ev2 above evaluated applied ihe iha
    obtain ⟨m1, evaluated'⟩ := ihe
    obtain ⟨m2, applied'⟩ := iha
    exact ⟨_, Run.resolve above evaluated' applied'⟩
  next =>
    intro st args env p tail q rest fields tailFields
    exact ⟨_, Run.eq fields tailFields⟩
  next =>
    intro st args env p tail q rest fields tailFields
    exact ⟨_, Run.cons fields tailFields⟩
  next =>
    intro st args env p rest fields
    exact ⟨_, Run.atom fields⟩
  next =>
    intro st args env p rest x y fields pair
    exact ⟨_, Run.car fields pair⟩
  next =>
    intro st args env p rest x y fields pair
    exact ⟨_, Run.cdr fields pair⟩
  next =>
    intro st st1 args env value result readable built
    obtain ⟨meter, built'⟩ := buildTree_covered built
    exact ⟨_, Run.readObject readable built'⟩
  next =>
    intro st args env p rest value fields tree
    exact ⟨_, Run.printObject fields tree⟩
  next =>
    intro st env
    exact ⟨_, Run.printLine st env⟩
))
/-- Every original finite Eval derivation can be instrumented. No rule or
allocation order is excluded by the resource relation. -/
theorem eval_covered (cfg : Lisp.Builtins) {st st' : State} {e env result : Int} {events}
    (run : Word.Eval cfg st e env st' result events) :
    ∃ meter, Run cfg st (.eval e env) st' result events meter := by
  refine Word.Eval.rec
    (motive_1 := fun st e env st' result events _ =>
      ∃ meter, Run cfg st (.eval e env) st' result events meter)
    (motive_2 := fun st args env st' result events _ =>
      ∃ meter, Run cfg st (.evlis args env) st' result events meter)
    (motive_3 := fun st clauses env st' result events _ =>
      ∃ meter, Run cfg st (.evcon clauses env) st' result events meter)
    (motive_4 := fun st fn args env st' result events _ =>
      ∃ meter, Run cfg st (.apply fn args env) st' result events meter)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  coverage_branches

/-- Every original finite Evlis derivation can be instrumented. No rule or
allocation order is excluded by the resource relation. -/
theorem evlis_covered (cfg : Lisp.Builtins) {st st' : State} {args env result : Int} {events}
    (run : Word.Evlis cfg st args env st' result events) :
    ∃ meter, Run cfg st (.evlis args env) st' result events meter := by
  refine Word.Evlis.rec
    (motive_1 := fun st e env st' result events _ =>
      ∃ meter, Run cfg st (.eval e env) st' result events meter)
    (motive_2 := fun st args env st' result events _ =>
      ∃ meter, Run cfg st (.evlis args env) st' result events meter)
    (motive_3 := fun st clauses env st' result events _ =>
      ∃ meter, Run cfg st (.evcon clauses env) st' result events meter)
    (motive_4 := fun st fn args env st' result events _ =>
      ∃ meter, Run cfg st (.apply fn args env) st' result events meter)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  coverage_branches

/-- Every original finite Evcon derivation can be instrumented. No rule or
allocation order is excluded by the resource relation. -/
theorem evcon_covered (cfg : Lisp.Builtins) {st st' : State} {clauses env result : Int} {events}
    (run : Word.Evcon cfg st clauses env st' result events) :
    ∃ meter, Run cfg st (.evcon clauses env) st' result events meter := by
  refine Word.Evcon.rec
    (motive_1 := fun st e env st' result events _ =>
      ∃ meter, Run cfg st (.eval e env) st' result events meter)
    (motive_2 := fun st args env st' result events _ =>
      ∃ meter, Run cfg st (.evlis args env) st' result events meter)
    (motive_3 := fun st clauses env st' result events _ =>
      ∃ meter, Run cfg st (.evcon clauses env) st' result events meter)
    (motive_4 := fun st fn args env st' result events _ =>
      ∃ meter, Run cfg st (.apply fn args env) st' result events meter)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  coverage_branches

/-- Every original finite Apply derivation can be instrumented. No rule or
allocation order is excluded by the resource relation. -/
theorem apply_covered (cfg : Lisp.Builtins) {st st' : State} {fn args env result : Int} {events}
    (run : Word.Apply cfg st fn args env st' result events) :
    ∃ meter, Run cfg st (.apply fn args env) st' result events meter := by
  refine Word.Apply.rec
    (motive_1 := fun st e env st' result events _ =>
      ∃ meter, Run cfg st (.eval e env) st' result events meter)
    (motive_2 := fun st args env st' result events _ =>
      ∃ meter, Run cfg st (.evlis args env) st' result events meter)
    (motive_3 := fun st clauses env st' result events _ =>
      ∃ meter, Run cfg st (.evcon clauses env) st' result events meter)
    (motive_4 := fun st fn args env st' result events _ =>
      ∃ meter, Run cfg st (.apply fn args env) st' result events meter)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  coverage_branches

theorem executes_covered {cfg st call st' result events}
    (run : Executes cfg st call st' result events) :
    ∃ meter, Run cfg st call st' result events meter := by
  cases call with
  | eval e env => exact eval_covered cfg run
  | evlis args env => exact evlis_covered cfg run
  | evcon clauses env => exact evcon_covered cfg run
  | apply fn args env => exact apply_covered cfg run

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.buildTree_covered
#print axioms SectorLisp.Word.Metered.assoc_covered
#print axioms SectorLisp.Word.Metered.pairlis_covered
#print axioms SectorLisp.Word.Metered.collect_covered
#print axioms SectorLisp.Word.Metered.eval_covered
#print axioms SectorLisp.Word.Metered.evlis_covered
#print axioms SectorLisp.Word.Metered.evcon_covered
#print axioms SectorLisp.Word.Metered.apply_covered
#print axioms SectorLisp.Word.Metered.executes_covered
