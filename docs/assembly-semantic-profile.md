# Assembly semantic profile obligations

The pinned `sectorlisp.S` and `lisp.c` are different implementations. Existing
`SectorLisp.Lisp` rules describe the C profile. Reusing its heap/tree theorems
requires explicit correspondence; changing only builtin offsets does not make
those evaluator rules a specification of the fixed assembly.

This note records source-level differences to settle before the evaluator
refinement. It does not claim that the complete assembly executes correctly.
Bindings to the source snapshot and a retained public design explanation are in
`evidence/assembly-semantic-profile.json`.

| Feature | Pinned assembly behavior to model | Existing C-profile rule |
|---|---|---|
| Builtin offsets | NIL=0, T=4, QUOTE=12, COND=18, READ=23, PRINT=28, CAR=34, CDR=38, CONS=42, EQ=47, ATOM=50; resolve above 50 | Different numeric offsets in `cBuiltins` |
| NIL evaluation | Eval tests AX=0 and returns directly | `Eval.symbol` uses Assoc for every atom, including NIL |
| Assoc | The loop has hit/miss paths and no NIL stop check | `Assoc.nil` returns NIL for an empty environment |
| Pairlis | Allocate `(parameter,value)`, prepend it to env, then iterate over remaining params/args; later duplicate parameters take precedence | Both recursive C argument orders preserve the first parameter's precedence |
| Evlis | Save the original cdr on the stack before evaluating the head | The C-profile rule fetches the cdr again after the head evaluation |
| COND | Tail branch into Evcon; the selected body tail-enters Eval, without an extra outer GC epilogue | `Eval.conditional` adds collection at the original Eval frontier |
| Function resolution | Lookup directly via Assoc, then enter Apply with the saved argument list | C profile expresses resolution via symbol Eval followed by Apply |
| PRINT return | Intentionally unspecified, subject to actual register and BIOS behavior; output is still an intended observable effect | Both C-profile print rules force the returned pointer to NIL |
| READ look-ahead | BP preserves the cached keyboard AX and `.ifRead` copies BP to DX | Object I/O events do not yet describe cached characters, strings or BIOS |
| GC | Car-first recursion, upward four-byte scratch cells and forward byte move | Logical collection admits two orders; C physical proofs use negative word offsets |

Raw EQ remains pointer identity, not equality of the unfolded trees. GC copies
shared new cells independently, so heap identity and allocation order cannot be
erased merely because the same tree is represented. The existing logical heap
and collection machinery can still be reused where their contracts apply.

Some differences can be reconciled under derived invariants. For example,
saving the cdr or fetching it again gives the same pointer if the caller's old
heap fields survive evaluation. That preservation must be proved. Other
observable differences, such as duplicate-parameter precedence or PRINT's
unspecified return, must be expressed in the assembly profile rather than
silently imported from C.

## Public design explanation

Hikaru Ikuta's 2022-01-12 article,
[Extending SectorLISP to Implement BASIC REPLs and Games](https://woodrush.github.io/blog/posts/2022-01-12-sectorlisp-io.html),
says that “the return value of PRINT is designed to be undefined to save the
program space.” It demonstrates a lambda with repeated parameters to obtain
the last value of a sequence. It also discusses context-dependent PRINT return
values and READ look-ahead caching. The retained HTML/text and their hashes
allow that design statement to be checked. The article is design context; the
pinned assembly and machine proof determine the actual execution contract.

In particular, `.PrintAtom` terminates after LODSB loads a zero into AL. That
alone does not specify all of AX. `PutChar` writes AH=0x0e, invokes INT 0x10 and
exchanges AX/DX. A precise return theorem therefore requires the specified BIOS
register effects and calling state. We have not proved a complete PRINT return
trace or classified every possible returned word. We must not assume NIL, or
invent a BIOS assumption solely to force equivalence with the C return value.

The eventual semantic model needs a precise treatment of unspecified PRINT
returns, well-formed symbol/environment inputs and resource conditions. Its
refinement must preserve the defined results and observable I/O behavior.
No new evaluator semantics, full I/O proof or end-to-end theorem is supplied by
this source review; those remain required work.
