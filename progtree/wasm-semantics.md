# WebAssembly machine and runtime semantics

This tree records the current machine/runtime connection. [The interpreter tree](interpreter-wasm.md) tracks source correctness and its remaining scope. The [previous detailed machine tree](https://github.com/jcguu95/verified-sectorlisp/blob/e59f79dfde43c126442a4d0218595ab32cd8c8f7/progtree/wasm-semantics.md) remains in Git history; its repeated older unchecked milestones are superseded by the proof sources below.

## Completed current-module connection

- [x] Reuse pinned Iris-Wasm Lean semantics for actual instructions, memory, calls and host continuations — [proof project and dependency pins](../wasm-interpreter-proof).
- [x] Decode the complete current shipped module, every section and all32 native functions — [RepairedWholeModule.decoded](../wasm-interpreter-proof/SectorLispWasm/RepairedWholeModule.lean).
- [x] Validate and instantiate that exact decoded module with its canonical imports and deterministic data-written store — [RepairedData.shipped_instantiates](../wasm-interpreter-proof/SectorLispWasm/RepairedData.lean).
- [x] Derive actual function/global/memory/table bindings, original names and builtin pointer-table bytes — [AllocatedProfile](../wasm-interpreter-proof/SectorLispWasm/AllocatedProfile.lean), [InitialData](../wasm-interpreter-proof/SectorLispWasm/InitialData.lean), [InitialBuiltins](../wasm-interpreter-proof/SectorLispWasm/InitialBuiltins.lean) and [RepairedEvaluatorProfiles](../wasm-interpreter-proof/SectorLispWasm/RepairedEvaluatorProfiles.lean). The actual initialized31-name/12-builtin layout is connected; arbitrary older metadata witnesses are separate.
- [x] Execute actual native36 warm-up and derive restored READ/Eval state for accepted browser settings — [RepairedBrowserWarmup](../wasm-interpreter-proof/SectorLispWasm/RepairedBrowserWarmup.lean).
- [x] Connect complete READ, new name bytes, record-derived atomic fields and finite memory growth — [RepairedReadAtomicView](../wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean), [RepairedReadFieldSemantics](../wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean) and [RepairedRecordReadValue](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordReadValue.lean). The obsolete protected atomic-domain requirement was disproved and replaced.
- [x] Compose all18 source-certificate constructors through four actual Eval/Evlis/Evcon/Apply simulations, preserving complete memory/state and ordered I/O — [RepairedRecordCertifiedMutualSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). Certificate construction for finite carried-source Eval is proved in [RepairedRecordSourceCertificates](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCertificates.lean).
- [x] Construct actual initialized READ31, host/cache boundary and full Eval22 for finite carried-source execution — [RecordConcrete.source_program](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean). Source costs/certificates are derived; finite source/resource/host assumptions remain explicit. [Verify the main and supporting entries](../audit.md#wasm-all18-source-certificates-and-actual-program).
- [x] Prove actual pending abort4 is terminal and execute complete zero-condition require5 to that boundary — [HostFailure](../wasm-interpreter-proof/SectorLispWasm/HostFailure.lean) and [RequireFailure](../wasm-interpreter-proof/SectorLispWasm/RequireFailure.lean).

- [x] Connect actual zero-fuel tick/Eval22, including the restored initialized store, and invalid-pointer decoder calls to terminal abort4 — [EntryFuelFailure](../wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean) and [DecodeFailure](../wasm-interpreter-proof/SectorLispWasm/DecodeFailure.lean). Other guard triggers and failed host observations remain open.

- [x] Construct the permitted failed memory.grow path through complete ensure7 and current restored initialization — [InitializedEnsureFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedEnsureFailure.lean). Successful growth can coexist in the existing semantics; no deterministic-growth claim is made.

- [x] Retain output/event appends and earlier mutation writes at actual pending host failures, preserve all normal replies and prove absence of normal continuation — [HostFaultModel](../wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean), [HostFaultExecution](../wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean). This extends the existing BrowserRun host observations rather than supplying exception return values.

- [x] Connect actual alloc12 capacity failure to terminal abort4, preserving its one-tick fuel/step changes and unchanged heap count/memory, with initialized zero-capacity bindings derived — [InitializedAllocFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedAllocFailure.lean).

- [x] Execute atomic field-span overflow through the actual addr9 branch/block/native call to abort4, before either field load; derive current restored initialized bindings and preserve store/caller/world — [AddrFailure](../wasm-interpreter-proof/SectorLispWasm/AddrFailure.lean), [InitializedAddrFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedAddrFailure.lean). [Verify the entries](../audit.md#wasm-atomic-address-failure).

- [x] Preserve accumulated host faults through actual suffix/label/native contexts and successful prefixes; construct complete emit23/24 output/event-limit paths with retained byte/event/hit observations and initialized bindings — [HostFaultContext](../wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean), [EmitFailure](../wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean), [InitializedEmitFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedEmitFailure.lean). [Verify these entries](../audit.md#wasm-accumulated-host-failure-execution). Full READ/Eval/Apply/GC/PRINT failure integration remains below.

## Remaining full-scope connection

These children expose the existing connection work. The [interpreter tree](interpreter-wasm.md#remaining-full-scope-requirements) gives the concrete caller/source breakdown.

- [ ] Connect all interpreter failures and exact failed host observations to this same machine semantics.
  - [ ] Cover later recursive fuel exhaustion and remaining native guards, including atom/cell/field/input/binding/GC/PRINT failures — [interpreter failure breakdown](interpreter-wasm.md#remaining-full-scope-requirements).
  - [ ] Compose failed observations through full READ/Eval/Apply/GC/PRINT prefixes and saved contexts — [HostFaultContext](../wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean) proves the general rules; complete concrete integration remains open.
  - [ ] Establish admitted host count/mutation bounds and preserve all earlier output/events/writes at the complete interpreter boundary — [HostFaultModel](../wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean), [HostFaultExecution](../wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).
- [ ] Complete raw-field/original-specification correspondence through the full interpreter theorem.
  - [ ] Connect corrected READ and original metadata beyond the finite carried-source interface — [RepairedReadFieldSemantics](../wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean).
  - [ ] Cover raw PRINT words and large-heap aliases — [RepairedPrintWordDecode](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean).
  - [ ] Cover older metadata and allowed mixed-GC outcomes through recursive callers — [RepairedRecordCertifiedMutualSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean).
- [ ] Verify final full-scope correctness against the actual shipped module and host contract.
  - [ ] Combine full success/failure source correspondence with actual binary decoding/initialization and complete state/ordered observations.
  - [ ] Audit the final declaration and assumptions and expose a reproducible [audit.md](../audit.md) entry. The finite carried-source main does not complete these remaining requirements.

The existing host model constrains normal replies of the actual imports. A proof of a browser engine or unrestricted JavaScript is outside this machine model; failed host observations needed by the interpreter contract remain listed above. [audit.md](../audit.md) records exact declarations, assumptions and checked commands; [the verification archive](../docs/verification-archive.md) preserves earlier evidence.
