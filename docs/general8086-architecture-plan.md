# General Intel 8086 architectural semantics plan

This new goal extends the existing used subset to the Intel 1979 8086 architectural specification. The completed SectorLisp certificate at commit `69cb3b1c29ec308c46834b38faca737cf013448d` remains intact. No simulator product is part of this phase.

Primary authority is the retained October 1979 manual, printed pages **2-3–2-72 and 4-18–4-37**. Supporting figures outside that range may be cited explicitly when a primary page refers to them. Page totals and opcode names measure inventory, not completed semantics.

All new definitions use `SectorLisp.Intel8086` in `SectorLisp/Intel8086/`. Existing `SectorLisp/X86` definitions and proofs are read-only inputs. Root owns state/external-event semantics drafts; A owns instruction/data/flags drafts; B owns encoding/addressing/prefix drafts. The formal owner alone integrates repository sources and seals remote host artifacts. Each writer retains an isolated LSP session and writable output directory.

| Batch / proposed module | Content | Dependency / acceptance |
| --- | --- | --- |
| 1 State, MemoryIO, Flags | Architectural state, memory versus port I/O, defined/undefined flags and control state | Exact manual clauses, explicit nondeterminism and interface review; root/A agree before downstream use |
| 2 Alu, Transfer, Control, String | Arithmetic, logical, data transfer, branch/call/return and string actions | Small independent actions, flag/write/frame checks; per-action remote host diagnostics and formal receipts |
| 3 Addressing, Prefix, Decoder | Effective address, segment defaults/overrides, operand encodings, prefix composition and lengths | B's complete matrix linked to semantic actions; unimplemented cells stay open |
| 4 Interrupt, Reset, Execution | Software/external interrupts, priority/shadows, reset, execution sequence and permitted boundary events | Root's exact manual assumptions; no accidental RAM abstraction for ports or unconditional deterministic undefined state |
| 5 Coverage, LegacyBridge | Complete specification/encoding ledger and explicit correspondence to the existing used subset | Every required clause gets a checked implementation and validation record; existing SectorLisp model is preserved |

These are proposed module boundaries, not existing verified Lean modules. Root's State/MemoryIO interface is pending; the owner will not write competing state definitions. Architectural registers may reuse existing Word/Byte/register types through explicit imports. Machine control state remains separate from architectural state. Decoder and semantic action interfaces must avoid duplicated public names or copied common providers.

For each small batch, record a manual clause and source hash, reviewed action and undefined behavior, actual remote host LSP version/diagnostics, formal compile receipt and axiom audit, and a pinned closure archive. `draft`, `reviewed`, `LSP-zero`, `formal-success`, and `sealed` are distinct states. No full-ISA completion flag is set at scaffold time.

New formal modules import only actual sealed dependencies. Writer virtual documents may use clearly labeled draft inline blocks; formal integration replaces exact blocks with real imports and checks duplicate namespaces. The final validation uses an owner workspace/output directory separate from all writer spools and existing artifacts.

Open scope decisions include precise external environment relations, interrupt sampling/shadows, undefined/reserved behavior, instruction queue and execution-sequence abstraction. The aim is architectural manual correspondence, not silicon, electrical timing, undocumented behavior or a claim that every software program terminates. These distinctions must be resolved explicitly rather than silently excluded.

Initial [official remote host authority](../evidence/general8086-remote-initial-authority.json), 2026-12-09 19:27–19:28 UTC−6: root/A/B original Lean PIDs are alive on1554 with initialized servers and the pinned runtime. Owner formal transport is connected to1147; new-module environment qualification is pending. No daemon was restarted and no unknown job was replayed.

## First formal batch

The original State/reset interface snapshot `920fa8…` completed remote host compilation at19:40:56UTC−6, exit0. Its [sealed evidence](../evidence/general8086-state-r1-sealed.json) binds two current imported artifacts and three axiom-free reset theorems. This verifies the stated reset facts and initial type definitions, not queue/interrupt/bus behavior or complete architecture coverage. The pending `PortAddress` rename is a distinct source version.

- Current State: [sealed modular evidence](../evidence/general8086-state-r2-sealed.json), source `1a986d58f5e495452ff4c8ecff61ae4658c2efcabb4ea2396a84bcb96f097637`, 3 audits. Only this batch’s definitions/theorems are qualified; complete architecture remains open.

- Current Operand: [sealed modular evidence](../evidence/general8086-operand-r2-sealed.json), source `875567893dba88b6c498541e8455dc1d5734b90eaf3d3b1b1e26d17b8eeb442c`, 0 audits. Only this batch’s definitions/theorems are qualified; complete architecture remains open.

- Current Instruction149: [sealed real-module evidence](../evidence/general8086-instruction-r3-sealed.json), source `1b8794d86196d03f59a6b32fe52c8c8894780882bd7e6089c39f894b11569963`, actual OD23:40:04 UTC−6, four fresh clean imports. This checks the typed instruction/form-validity definitions; no standalone axiom audits were requested. Decode458 and full architecture remain pending.

- Current Arithmetic: [sealed real-module evidence](../evidence/general8086-arithmetic-r3-sealed.json), source `c390f798b6e3421b7f0f5c8ee2338e814eea0e85fb0df726dc4f75e5c114d7bc`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current Decode: [sealed real-module evidence](../evidence/general8086-decode-r3-sealed.json), source `bc64d22119c0b9258b2bcb6df7da10197a9be1d1e66c040d64d02b44b96a26a9`, 0 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MemoryIO: [sealed real-module evidence](../evidence/general8086-memoryio-r3-sealed.json), source `cc67189c4b847007138fec9b1c885a12b37865240e14bbd5a1f705b4811e7d12`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

All six current real modules are [sealed](../evidence/general8086-six-module-owner-current.json). The [51-module source graph](../evidence/general8086-owner-full-importgraph-r2012.json) includes preferred PrefetchBus130 and ExecutionData246/ExecutionPhases133; its aggregate elaboration and manual correspondence remain pending. Root17 inline8-source/29-audit evidence and the failed earlier newopen16 are [preserved separately](../evidence/general8086-owner-r2012-source-preservation.json). Full22 obligations and core90 coverage remain open.

- Current BusAccess: [sealed real-module evidence](../evidence/general8086-busaccess-r4-sealed.json), source `06792fa534833e08e4cef2b61c0aa315e4a7de671df4c4e88e3197b69ed71e61`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current OperandBus: [sealed real-module evidence](../evidence/general8086-operandbus-r4-sealed.json), source `6bf1d591fd44676551f048b7b60d5c86b75accedac6691658c29cc295556cc5c`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current PrefetchQueue: [sealed real-module evidence](../evidence/general8086-prefetchqueue-r4-sealed.json), source `b1adc456193f295ee38251df4c46dfd033e4166db0518509c9cd3bf6d4b6f73e`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current PrefetchBus: [sealed real-module evidence](../evidence/general8086-prefetchbus-r4-sealed.json), source `70a06d2baff1e755a6cdbcaa4e4347dfd1d7ae1b112da538b8fde6f7339491f9`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ArithmeticBus: [sealed real-module evidence](../evidence/general8086-arithmeticbus-r5-sealed.json), source `64f3be74fea29a42e7ad95a381ebb9406dcc3551e265d87bbb590a87daff60ad`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptControl: [sealed real-module evidence](../evidence/general8086-interruptcontrol-r5-sealed.json), source `af5043a107f369fd5c5e22cab482e55343d80c275d6ed3b54a0aff7a9b1fdb9d`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current BusControl: [sealed real-module evidence](../evidence/general8086-buscontrol-r5-sealed.json), source `b8a5c711b112fe2a62e8a874028cd3f52cefc16946f93c9b8390d28c961a8674`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RegisterTransfer: [sealed real-module evidence](../evidence/general8086-registertransfer-r5-sealed.json), source `b72375e8b394ad6a325cff2246cb0809f48e30fb4285f29e4ac851fd200709d8`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StackBus: [sealed real-module evidence](../evidence/general8086-stackbus-r5-sealed.json), source `2baa3bc93a50ccace9b5ce82bf24f5dac53698c9e324b842168a45e0dc1f4024`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current CallBus: [sealed real-module evidence](../evidence/general8086-callbus-r5-sealed.json), source `0fed3b5ea81561a0f46e1b43881f8a5f67d1ebdbc5b82bd62156b355c9c2701e`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FlagsImage: [sealed real-module evidence](../evidence/general8086-flagsimage-r5-sealed.json), source `1c7e244399736c4d5cc9606d12ccf9bb263db9cb9ff2ac55959ba9f5f2623bf1`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptEntry: [sealed real-module evidence](../evidence/general8086-interruptentry-r5-sealed.json), source `f513cdb5ea6531b5628087d74e057263d8f6139f5c8b2c674d864342d1c3c20a`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ControlFlow: [sealed real-module evidence](../evidence/general8086-controlflow-r5-sealed.json), source `0e05ed40b0c45c5d9a592b917d872ad3c39253d0777fb148927a70d2f7051d53`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalValues: [sealed real-module evidence](../evidence/general8086-decimalvalues-r5-sealed.json), source `acf2d20e874c29b89b24d8468e846893ea5d75d571fdb0a9c159d23f098fa0c9`, 0 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MultiplyDivide: [sealed real-module evidence](../evidence/general8086-multiplydivide-r5-sealed.json), source `33f73159ddb2f4f454f8f72946d7ded5c955e16f1b7f73dc12cbd8b696713c6b`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current SignExtension: [sealed real-module evidence](../evidence/general8086-signextension-r5-sealed.json), source `b633871e4f0f596ed511f58d5f57fcb25a75c1056f593c195e2ced2f484e62ef`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalAction: [sealed real-module evidence](../evidence/general8086-decimalaction-r5-sealed.json), source `4397ea156bcb6dc08c294f84c0bffc9a9a564c83c811ab990c4557efec4b68da`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalSignAdapter: [sealed real-module evidence](../evidence/general8086-decimalsignadapter-r5-sealed.json), source `d0a02c07a6956c264b932bfcad3788e431455719e104fa4f79c5d04af1a8755a`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current Retirement: [sealed real-module evidence](../evidence/general8086-retirement-r5-sealed.json), source `c78922e690e703c59e709d77501c86a92e31adea416bfcc7368c7a19fdd9fcdb`, 10 requested audits. This qualifies the exact current module; full architecture remains open.

- Current TransferBus: [sealed real-module evidence](../evidence/general8086-transferbus-r5-sealed.json), source `a06d15ffb2f8a79c0b79177416e6924c7f89a5b6e4784d51bb19ecad65b56015`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ReturnBus: [sealed real-module evidence](../evidence/general8086-returnbus-r5-sealed.json), source `4a50f9edcecc8e17d959090d211940586c8b833978ee998cc43f9cbb50c56428`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current JumpBus: [sealed real-module evidence](../evidence/general8086-jumpbus-r5-sealed.json), source `44fd92c90a257a42bd379e817314918595e02c907c0dd190ea6d8d3d56034370`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current PortBus: [sealed real-module evidence](../evidence/general8086-portbus-r5-sealed.json), source `47ff0c7e90206fc40b5638ac6d2fe01c5ec5abf5d16d3a38cddaa96277208039`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FlagData: [sealed real-module evidence](../evidence/general8086-flagdata-r5-sealed.json), source `ce0ada590ad9f7a3fc1703d843e897d12000225d7bfcad568df3759fa404ec10`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FlagBus: [sealed real-module evidence](../evidence/general8086-flagbus-r5-sealed.json), source `1a74a8e12411c26b3847fbb028b8c092af40bf78c361387acb8135d954a0ffde`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current EscapeBus: [sealed real-module evidence](../evidence/general8086-escapebus-r5-sealed.json), source `74e80a4bf9569b3331d8874f855c354db0a520572f68d1135bd50a2a143fa735`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ShiftRotate: [sealed real-module evidence](../evidence/general8086-shiftrotate-r5-sealed.json), source `948033885f15671a1d2aa3f92a51cec3cedeba5dc3710ca564836b3a96141960`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current BusControl: [sealed real-module evidence](../evidence/general8086-buscontrol-r6-sealed.json), source `98c470a86d3d7e5a428a397f40347480985de35aa873b781b2adbd7a5dadaa6e`, 8 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ShiftRotateBus: [sealed real-module evidence](../evidence/general8086-shiftrotatebus-r5-sealed.json), source `acd08f5f970bfea46becf8d2e63a771d609cd3b05001bc577d7a2af7d05d6486`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalAction: [sealed real-module evidence](../evidence/general8086-decimalaction-r6-sealed.json), source `ced7f563460384261790916f7d2b3b746407eb420f8a0fd288b1f92859ed35d9`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalSignAdapter: [sealed real-module evidence](../evidence/general8086-decimalsignadapter-r6-sealed.json), source `d0a02c07a6956c264b932bfcad3788e431455719e104fa4f79c5d04af1a8755a`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MultiplyDivideAction: [sealed real-module evidence](../evidence/general8086-multiplydivideaction-r5-sealed.json), source `526e3ee0e0210bd62e64ac1eaf7bedc9b46e4401592fc29018b98ad0842c5d32`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MultiplyDivideBus: [sealed real-module evidence](../evidence/general8086-multiplydividebus-r5-sealed.json), source `e31cfce45e76fb061dde2be9033da9b8d6fffa93c8fcdaf34e4cdb25f3c91f2f`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current IretBus: [sealed real-module evidence](../evidence/general8086-iretbus-r5-sealed.json), source `247afa8c3b8f1dd936e7edfd13bacf74f7a7f343692387bef36639b078518ec2`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StringData: [sealed real-module evidence](../evidence/general8086-stringdata-r5-sealed.json), source `aa6ce3f159b7a106fda336acb6765c7bb9d7b37232398ce3c01415d480104424`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StringBus: [sealed real-module evidence](../evidence/general8086-stringbus-r5-sealed.json), source `cf3f4dc9b7f01d88d8645f5ffbd139ec50d98179353f4ecd9a1d3bb3cbb59ee3`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ExecutionData: [sealed real-module evidence](../evidence/general8086-executiondata-r5-sealed.json), source `01c057db655a17cd586d6ea6a25ee3694eaa487c706f7881da844d1f6f3aeda6`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ExecutionPhases: [sealed real-module evidence](../evidence/general8086-executionphases-r5-sealed.json), source `195bee907a0b3b0758af240c671fd98ad0e53be4df2c31f9a10a7654f190d812`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FlagsImageCorrect: [sealed real-module evidence](../evidence/general8086-flagsimagecorrect-r5-sealed.json), source `70cba21aa2777932b37ed6d5af45d0a7247db7c46f44ad4fbcf534047804bcb7`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptBus: [sealed real-module evidence](../evidence/general8086-interruptbus-r5-sealed.json), source `603787ce6097306a3a866eb215393103e80c87cf699d0b80c79a856bc1aa90f5`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptLifecycle: [sealed real-module evidence](../evidence/general8086-interruptlifecycle-r5-sealed.json), source `abd6a0d8c1db509461a0b5b853b3851b56739af275dc629d000a3d2646e251b9`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptLifecycleFacts: [sealed real-module evidence](../evidence/general8086-interruptlifecyclefacts-r5-sealed.json), source `64c147bf637f46a377cafb53746ad278088ba4998db540a3a8ce2135c6103c0b`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current IretBusFacts: [sealed real-module evidence](../evidence/general8086-iretbusfacts-r5-sealed.json), source `ba26ed98776b5e0eb56fb1ae35c59545e359e8b8ccb40eb6b64fef877069b175`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current PlatformInvariant: [sealed real-module evidence](../evidence/general8086-platforminvariant-r5-sealed.json), source `db3e2634a09abfce4aac9da4c694fac5150382a00d9c6f4c0f055fe6f432d577`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RepeatRestart: [sealed real-module evidence](../evidence/general8086-repeatrestart-r5-sealed.json), source `ce610325b991e2e1fe654a3a95239743ec446e947934c707098e0b0559fa9b72`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ResetWait: [sealed real-module evidence](../evidence/general8086-resetwait-r5-sealed.json), source `5aa326d567838c0b3af0dffe1cf4e2e6ba1430e79f06a729782b5844b6655ce5`, 8 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StatusSignals: [sealed real-module evidence](../evidence/general8086-statussignals-r5-sealed.json), source `99c4c7f90c21e43124f0e50cc735519707bc9b4684b2da67fb2c8e2b82f850a5`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current Timing: [sealed real-module evidence](../evidence/general8086-timing-r5-sealed.json), source `4ec824f2b601f5ef3ee57d12edd29a66df3ff797f27b777135367ee4272c10ff`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current EpochInput: [sealed real-module evidence](../evidence/general8086-epochinput-r7-sealed.json), source `eedb9366cda10c8c68bfd95e7f1a2024d82861a733a37aae16fa1c99b9934a5e`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InputControl: [sealed real-module evidence](../evidence/general8086-inputcontrol-r7-sealed.json), source `8f9bb9b1f467c03958b19199b0e1d3c2b5d34eb74acf9ad13bf61bb858607c98`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RepeatControl: [sealed real-module evidence](../evidence/general8086-repeatcontrol-r7-sealed.json), source `f8b3fbf8603ff2e41ef86bd4a23e6e96903e0ee50d1451db4157519139fa8cbd`, 13 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RunControl: [sealed real-module evidence](../evidence/general8086-runcontrol-r7-sealed.json), source `15332d35deb3c56dba011b053272ef77914df37c8d6d93ae2280525adcde1b19`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current TimingReferenceData: [sealed real-module evidence](../evidence/general8086-timingreferencedata-r7-sealed.json), source `895e1050ba735a90b5273c36982d8fc6e52c998f4ad642862117479762fcaf72`, 0 requested audits. This qualifies the exact current module; full architecture remains open.

- Current TimingEncodedLookup: [sealed real-module evidence](../evidence/general8086-timingencodedlookup-r7-sealed.json), source `bda8b4cbb4554a1e3d3e58c9d64e250cfe39938394be8d6c0ae78494b6c481a7`, 0 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StosWordAbort: [sealed real-module evidence](../evidence/general8086-stoswordabort-r7-sealed.json), source `4a7a9385822458f9c32982f8ab48fbea94b5d1c9071331c93e4a112dd42d5452`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current TimingInstantiation: [sealed real-module evidence](../evidence/general8086-timinginstantiation-r7-sealed.json), source `c9c920e2704ae11e83925283e68c224b53d936553e79aef5fc596da9672f2292`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current InterruptEntryAbort: [sealed real-module evidence](../evidence/general8086-interruptentryabort-r7-sealed.json), source `5e703c9153032f5aa1f41333145856a8cb78248a9aa766bba61d1d8251d07e08`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current JccTableFlags: [sealed real-module evidence](../evidence/general8086-jcctableflags-r7-sealed.json), source `de51e6d6726268f4d06872f1f101659558403d4eb6b57b0c22b31c723e3d8774`, 10 requested audits. This qualifies the exact current module; full architecture remains open.

- Current TimingRemaining12: [sealed real-module evidence](../evidence/general8086-timingremaining12-r7-sealed.json), source `6c0160d9617d58ba42848aa7ad59a4c762bf5dab5d197962150ba00dbc25f307`, 0 requested audits. This qualifies the exact current module; full architecture remains open.

- Current StosWordDispatch: [sealed real-module evidence](../evidence/general8086-stosworddispatch-r7-sealed.json), source `90cbdb6daf597176691e8429e4d8a0c97c7da399f7ecbe9ad6ac70ce5213ed62`, 8 requested audits. This qualifies the exact current module; full architecture remains open.

- Current PrefixSourceSoundness: [sealed real-module evidence](../evidence/general8086-prefixsourcesoundness-r7-sealed.json), source `36383c2b4714b2230fc210b87dcf3e904bc3936ba9d319f5097218fe6412f872`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MovWordAbort: [sealed real-module evidence](../evidence/general8086-movwordabort-r7-sealed.json), source `c8ec105c2135788a7277ad96bc911ff8894e112d046cf399740e970646f27ea3`, 19 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ManualFigure421: [sealed real-module evidence](../evidence/general8086-manualfigure421-r8-sealed.json), source `c646d943454b0ebccbac86bba196c712470f528705850222192004c57941cdc8`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalASCIIFixExample: [sealed real-module evidence](../evidence/general8086-decimalasciifixexample-r7-sealed.json), source `e65dfc95f0c2429b132813df35613577f7720d20e27d4c86533c4b664610ccac`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalASCIIUniversal: [sealed real-module evidence](../evidence/general8086-decimalasciiuniversal-r7-sealed.json), source `21c8d296de7c94c0ec88e70c4edd854020269ab2ce253b4337a6d4120f4d1420`, 4 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalASCIIArithmetic: [sealed real-module evidence](../evidence/general8086-decimalasciiarithmetic-r7-sealed.json), source `7de50886f219d7f3a569c615a54948a04a75186cada1722edd83c7caa82f0f22`, 15 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalASCIIUniqueness: [sealed real-module evidence](../evidence/general8086-decimalasciiuniqueness-r7-sealed.json), source `19e0a4a804b2bea329f3bc553bd8ff67bbc32cbfc077b59e553500657ea013fb`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DecimalASCIIEffects: [sealed real-module evidence](../evidence/general8086-decimalasciieffects-r7-sealed.json), source `59ac09b38607493674f239b7adf99d064cf5b02eb997a15501595b8580bea382`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RqgtPendingGrant: [sealed real-module evidence](../evidence/general8086-rqgtpendinggrant-r7-sealed.json), source `95808b3df7401e141f0ae2ce919cd9c639cb6687667143aaa64a4cd0b7451d97`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MandatoryRequestSampling: [sealed real-module evidence](../evidence/general8086-mandatoryrequestsampling-r7-sealed.json), source `05d40633a4527b7ba54bc58916d8a748a82e920afe4f77bf0d2036d58a3f2b41`, 8 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RequestObservation: [sealed real-module evidence](../evidence/general8086-requestobservation-r7-sealed.json), source `843fd6d3fe3fc32e6dc4c57768512da752d05314a05dbf68bf4ee60a17a5aa67`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RequestEpochInput: [sealed real-module evidence](../evidence/general8086-requestepochinput-r7-sealed.json), source `528b2aa9a78d4823a6892391d1bce37887a24ac2664cb7e1adbb5c290e28f324`, 10 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MovWordCorrespondence: [sealed real-module evidence](../evidence/general8086-movwordcorrespondence-r7-sealed.json), source `7b60e214dd4310dd588525e701f16bfa116fdc8bb5d649aed7a44350148f9a0d`, 10 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MovWordReceipt: [sealed real-module evidence](../evidence/general8086-movwordreceipt-r7-sealed.json), source `3447fef276fd483236ed7aee94455b3f3ab4cb0bf9d30d351dc4fdcaa4357bd5`, 6 requested audits. This qualifies the exact current module; full architecture remains open.

- Current MovWordSuccess: [sealed real-module evidence](../evidence/general8086-movwordsuccess-r7-sealed.json), source `1c923f2f6f8043e4e44a79710379451830299e1b921e61fe115ab93fec76dfb1`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RamWordAlignment: [sealed real-module evidence](../evidence/general8086-ramwordalignment-r7-sealed.json), source `6555f683db0a8c3daebc1f300e122593328142088eddca175f50b4040d15bb9a`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DivideExceptionExecution: [sealed real-module evidence](../evidence/general8086-divideexceptionexecution-r7-sealed.json), source `590450c6a20370b9a4134c15160b6512463520ade6ebf08640e44a77d4032c64`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current DivideExceptionDispatch: [sealed real-module evidence](../evidence/general8086-divideexceptiondispatch-r7-sealed.json), source `ec51b2e766c66e172690d680e1f2d0ecab56c2c55d918217162aa0c95851048e`, 8 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ConditionalTransferManual: [sealed real-module evidence](../evidence/general8086-conditionaltransfermanual-r7-sealed.json), source `06d22c58e0f33dfe59659360763f8498707a42cd75a759fa13ad7b3023a7d9fd`, 19 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RequestRunControl: [sealed real-module evidence](../evidence/general8086-requestruncontrol-r7-sealed.json), source `18de168ea541e734018648440dae72af5e37efa97c3ad39b20483142bc462d9d`, 3 requested audits. This qualifies the exact current module; full architecture remains open.

- Current RequestResetControl: [sealed real-module evidence](../evidence/general8086-requestresetcontrol-r7-sealed.json), source `dc490ba43db4605c0f47c3ce0bdd705c9ad29c1effb331340a77ffa8bccad951`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ResetRequestDisposition: [sealed real-module evidence](../evidence/general8086-resetrequestdisposition-r7-sealed.json), source `90f5d7e7eedefc17e8bae8e6f61d21bff9d14d68128a78425295b19f2c042e9a`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current ActualCycleStatus: [sealed real-module evidence](../evidence/general8086-actualcyclestatus-r7-sealed.json), source `89368b414ea9b58f932d6fa532cab16a11978ed5a2caa0af13a8379271867591`, 12 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FetchDecodeStream: [sealed real-module evidence](../evidence/general8086-fetchdecodestream-r7-sealed.json), source `09b1a6f71743b29512953907c396ac87aa070331701916e98ced0d0eb16de155`, 9 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FetchInstructionExecution: [sealed real-module evidence](../evidence/general8086-fetchinstructionexecution-r7-sealed.json), source `dd52d0746d08153ad2085ab6e6919e8f7efdd168be6fb02738239f2f6eb6e154`, 7 requested audits. This qualifies the exact current module; full architecture remains open.

- Current FetchInstructionOwnerFacts: [sealed real-module evidence](../evidence/general8086-fetchinstructionownerfacts-r7-sealed.json), source `203ac2b23d8fd092951ca8911705e8f24df2efecfae30f0ae3c8c4f864516a1e`, 2 requested audits. This qualifies the exact current module; full architecture remains open.

- Current WaitHaltFetchControl: [sealed real-module evidence](../evidence/general8086-waithaltfetchcontrol-r7-sealed.json), source `b4f3a106d7728c72930f6c93be4b7c803dd83e34dd6e20efa8db0e17ec8fc78a`, 5 requested audits. This qualifies the exact current module; full architecture remains open.

- Current WaitHaltActionFacts: [sealed real-module evidence](../evidence/general8086-waithaltactionfacts-r7-sealed.json), source `e9cc398914d2b7c66efda2ee5f130d5cf544ba09c7be9dcdce9bf31370e34106`, 1 requested audits. This qualifies the exact current module; full architecture remains open.

- Current WaitInterruptRecognition: [sealed real-module evidence](../evidence/general8086-waitinterruptrecognition-r7-sealed.json), source `6c6653a428c056b18d602ba70eee9d70aa9aa3c9473a720afa0b8e00bead5ae1`, 2 requested audits. This qualifies the exact current module; full architecture remains open.
