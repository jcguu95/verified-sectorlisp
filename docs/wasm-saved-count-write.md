# Saved allocation index at the actual count write

Four modules add21 audited entries connecting the real caller local2 save to
its actual read/add/global-write steps and the same require continuation.
M6/M7/H07 and all33 original leaves remain open.

[AllocLocalSlots](../wasm-interpreter-proof/SectorLispWasm/AllocLocalSlots.lean)
proves caller local2 preservation through every supplied actual browser prefix
of the decoded alloc tail after setLocal2. Child local frames are separate;
Core, typed host, return and both growth outcomes remain covered. The actual
save derives slot presence and the original frame bound. Existing
NativeLocalSlots remains unchanged and still concerns local3.

[AllocIndexSteps](../wasm-interpreter-proof/SectorLispWasm/AllocIndexSteps.lean)
identifies the decoded getLocal2/const1/add/setGlobal1 fragment. Actual read and
add steps use the preserved saved index and reach the exact caller write source,
with unchanged store/frame/world. The same supplied projected parent records
are retained. Add has its exact word result without a supplied room premise.

[ActualGlobalWrite](../wasm-interpreter-proof/SectorLispWasm/ActualGlobalWrite.lean)
inverts every supplied actual setGlobal step, flat or labeled. The step supplies
the real global mapping, old global and successful update, preserving frame and
tail. Initial global presence is not a premise. The browser result has the
exact writeGlobal store and updated lookup; this is the existing operational
semantics, without an extra global-mutability claim.

[AllocSavedCount](../wasm-interpreter-proof/SectorLispWasm/AllocSavedCount.lean)
links the same save, comparison, require continuation, read, add and successful
write. The guard argument is the actual unsigned comparison result. The same
projected continuation reaches this caller's write source, so the previous
[require barrier](wasm-require-guard-history.md) derives a nonzero guard. This
gives index.toNat < limit.toNat, exact nonwrapping index+1 and strict increase.
The actual final global contains that successor. Slot/global presence, room,
nonzero and future success are not supplied as extra initial premises.

Program-counter shapes, primitive require/abort closure lookups and the actual
phase steps/projections remain explicit inputs. The original native12 entry
and whole original journal do not yet automatically provide these phase
witnesses. The old global's value is not yet identified with the saved index;
there is no general heap-count monotonicity result. Copy-phase order,
collector mark/base/newCount bounds and numerical active-mark order remain
unproved. Arbitrary initial_count, frozen READ versus ReadFields, older
metadata/raw PRINT aliases, all18 source cases and every allowed mixed-GC,
success, failure and host outcome remain in scope.

The actual decoded AllocBody, WAT alloc and pinned setGlobal semantics were
read. Four modules, current root and the
[public audit](../wasm-interpreter-proof/Audit/AllocSavedCount.lean) are checked
on OD with existing official Lean4.36.0 and unchanged pins. Six exact
source/output pairs,21 new audited entries and standard axioms are required;
previous253 entries are unchanged and not rerun, giving274 related entries.
Source support, formal verification, branch delivery and upstream acceptance
remain separate.

This work was aided by Muse Spark and Codex.
