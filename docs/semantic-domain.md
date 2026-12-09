# Semantic domain and behavior outside it

The dependency does not contain a blanket undefined-behavior result. Its
`AssemblyConcrete.Eval/Evlis/Evcon/Apply` relations describe successful finite
evaluations. Missing derivations do not themselves distinguish divergence,
invalid reads, an unavailable BIOS interaction, or an unrepresentable raw word.

`AssemblyLisp.EvalState.atomicFields : Nat → Option Cell` makes atom/NIL field
reads partial. The compiler's full assembly runtime keeps the original DS bytes,
so CAR/CDR use the actual words at those offsets. A raw word is in the typed
pointer domain only when it is below 32768 or is an aligned cell encoding.
The fixture `(CAR (QUOTE A))` reads 65; `(CDR NIL)` reads 76. Neither is a
generic type error in this profile. An absent atomic field supplies no successful
source rule; it does not supply an arbitrary-result rule.

`builtinKind` defines every numerical dispatch choice: above 50 resolves a
function, 50 is ATOM, 28 PRINT, 23 READ, 34 CAR, remaining values below 42 CDR,
42 CONS, and 43–49 EQ. Eval handles 12 QUOTE and 18 COND before Apply. Anonymous
Apply does not validate a LAMBDA tag. Pairlis binds later duplicate parameters
closer to the front of the dynamic environment. Extra arguments are evaluated
before the callee uses the parameters it needs.

The full compiler follows these existing decisions, rather than normalizing
them to a modern Lisp dialect. Its promise concerns successful source behavior
under the declared initial data representation, resource contract and firmware
profile. Correctness of that promise remains unproved. Lack of a source
derivation grants no optimizer permission to delete or invent behavior.

The ordinary BIOS test profile preserves registers and memory, except keyboard
AX and explicit event/world updates. INT and IRET execute their architectural
stack/control actions. The concrete dependency PRINT profile preserves heap, atomic fields, BP and
keyboard state. Mutation fixtures additionally state exact heap-word updates at
specified event indices; they stress saved Evlis tails, Evcon rereads and native
header guards in a broader machine profile. They are not derivations of the
concrete preserving PrintEffect relation. Neither profile claims to model every
physical BIOS.

Compilation errors, native heap/stack terminals, exhausted test fuel, exhausted
keyboard input and failed decoding are separate observations. Fuel exhaustion is
not called a semantic error. The initial subset compiler retains its narrower
explicit error policy; the full compiler does not claim dedicated errors for
unbound variables, unmatched COND or invalid atomic reads. Its metadata makes
those absent terminals null. Such programs may continue through the original
runtime; their behavior is not mislabeled as a successful typed derivation.

Default DS/ES/SS is 0x07c0 and CS is 0x2000. The full 64KB physical code region
is disjoint from the 64KB data region. The original runtime's data view remains
unchanged so Intern and raw field reads see the same bytes. Stack guard space
and heap guard words are explicit implementation resource restrictions. No
claim of unrestricted evaluation in finite 8086 memory is made.
