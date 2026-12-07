# Finite mutual reader machine refinement

`ReaderMachineRefinement.lean` proves constructive forward execution for finite
`ReadStack`, `ObjectStack`, and `ListStack` certificates. The three mutual
induction proofs discharge every recursive child machine execution hypothesis.
They cover READ182, prepared GetObject185, and GetList288, including nested lists
and physical Cons allocation.

The initial conditions explicitly include complete reader representation,
whole arithmetic and stack resources, spare RAM, code and segment constraints,
and an independent finite BIOS firmware supply and preservation environment.
The result contains actual ArchitectureCore and BIOS executions, exact ordered
keyboard and teletype events, caller and control frames, complete resulting
reader representation, and the remaining spare interval. The general caller
post preserves BX; Cons allocation may update CX through the heap frontier.

`scripts/verify-reader-mutual.py` checks the current sealed source and artifact
for every module in the 423-module root dependency closure and the 87-module,
201-audit new proof chain. It requires the broad exact closure verifier to pass
first. The original source integration record remains a historical record of
uncompiled drafts; the separate verification report records sealed evidence.

This is a conditional finite forward theorem. Arbitrary general reader paths,
global primitive-effect integration, the full evaluator, recursive GC,
the complete fixed binary, and physical BIOS hardware remain separate
obligations. The evidence report keeps those completion flags false.
