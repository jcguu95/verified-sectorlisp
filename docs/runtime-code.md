# Mutable symbols and instruction fetch

The fixed partition-enabled image has executable instructions through the RET
at offset 468. The NUL-separated Intern scan also traverses instruction bytes
as entries; its first empty entry in the initial byte table is at 471, after
zeros at 470 and 471. It is legitimate for Intern to write new symbols starting
there. The table/scan observation is source-bound static evidence; complete
Intern execution and symbol validity remain to be proved.

Consequently `CodeLoaded`, which fixes all 512 image bytes, is a useful initial
and local GC precondition but cannot be carried unchanged through arbitrary
successful symbol creation. `RuntimeCodeLoaded` instead fixes offsets below
471. `runtimeCode_symbol_store` derives preservation of that prefix for one
byte store with boot CS/DS and offset in [471,32768). This is not an assumed
whole-Intern postcondition.

There is a second issue: the mathematical CPU fetch looks up six bytes, even
for one-byte instructions. At IP=468 the final RET's look-ahead includes mutable
bytes 471–473. Requiring all six bytes to equal the image would silently exclude
valid post-Intern states. `step_runtime_window` requires only a fixed consumed
prefix and a decoder certificate valid for every suffix. Thus RET's C3 byte
suffices independently of later memory values. `runtime_final_ret_machine`
proves an actual fetched step, original SS:SP return IP and prefix preservation;
return-stack bounds and platform behavior remain additional obligations.

This does not yet migrate the existing Cons/GC proofs to the weaker relation or
prove evaluator/Intern correctness. Those proofs still explicitly require the
strong initial `CodeLoaded` relation. A full evaluator theorem must use the
weaker invariant, prove its preservation across symbol creation, and recheck
all dependent machine proofs. It must also retain the symbol encoding, bounded
string allocation, DF, keyboard/video BIOS and other environment conditions.
No complete-binary or hardware theorem is claimed here.

The eight declaration dependency records passed remote host in
`machine-runtime-code-r1-v2`, using only propext and Quot.sound. The source input
is `2967a0c7038ce3e42a60ed417418a006ea0fabfd`; its six imported/checked artifacts
and immutable bundle are bound by `evidence/machine-runtime-code-artifact-archive.json`.
Check with `python3 scripts/verify-machine-gc-staging-evidence.py machine-runtime-code`.
The failed v1 proof attempt is retained. Complete Intern execution and propagation
of this weaker code relation through GC/evaluator remain open.
