# Our Sector Lisp interpreter, written in Lean

[All progress trees](README.md) · [Project README](../README.md)

Implemented and finitely tested. Formal correctness against the evaluation relation is *not established*. The direct interpreter and the limited SourceEval reference are separate executables.

- [x] Implement the independent direct interpreter.
  - [x] Runtime state and events — [State](../sLispInterpreter/SlispInterpreter/Core.lean#L20) and [Event](../sLispInterpreter/SlispInterpreter/Core.lean#L9).
  - [x] Source preparation — [prepare](../sLispInterpreter/SlispInterpreter/Parser.lean#L70).
  - [x] Eval/Evlis/Evcon/Apply — [eval](../sLispInterpreter/SlispInterpreter/Core.lean#L262), [evlis](../sLispInterpreter/SlispInterpreter/Core.lean#L277), [evcon](../sLispInterpreter/SlispInterpreter/Core.lean#L286), [apply](../sLispInterpreter/SlispInterpreter/Core.lean#L298).
  - [x] Dynamic bindings — [assoc](../sLispInterpreter/SlispInterpreter/Core.lean#L218) and [pairlis](../sLispInterpreter/SlispInterpreter/Core.lean#L227).
  - [x] Allocation and car-first GC — [allocate](../sLispInterpreter/SlispInterpreter/Core.lean#L79), [copy](../sLispInterpreter/SlispInterpreter/Core.lean#L240), [collect](../sLispInterpreter/SlispInterpreter/Core.lean#L254).
  - [x] READ and PRINT — [readValue](../sLispInterpreter/SlispInterpreter/Core.lean#L175) and [printObject](../sLispInterpreter/SlispInterpreter/Core.lean#L197).
  - [x] Interactive REPL and test API — [repl](../sLispInterpreter/SlispInterpreter/Interactive.lean#L69) and [runFixture](../sLispInterpreter/SlispInterpreter/API.lean#L105).
- [x] Compare against the original 8086 implementation in finite tests — [validation records](../docs/verification-archive.md#historical-records).
- [ ] Prove the direct executable conforms to the [formal evaluation/GC/I/O specification](sectorlisp-semantics.md).
  - [ ] Establish a state representation and a finite-execution/resource contract.
  - [ ] Prove recursive evaluation, collection and I/O correspondence.
  - [ ] Compose a complete direct-interpreter correctness theorem.
- [x] Supply the compiler’s limited reference evaluator, `SourceEval`.
  - [x] Reference state and evaluation — [SourceEval.State](../sLispCompiler/SlispCompiler/SourceEval.lean#L10) and [SourceEval.eval](../sLispCompiler/SlispCompiler/SourceEval.lean#L63).
  - [x] State its existing limitation explicitly — [source note](../sLispCompiler/SlispCompiler/SourceEval.lean#L7).
  - [ ] Prove correspondence to the formal evaluation relation; correctness is *not established*.
