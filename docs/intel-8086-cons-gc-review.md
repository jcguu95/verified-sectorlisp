# Intel 8086 comparison for the Cons and GC instruction subset

This review compares the current Lean instruction definitions with the retained
Intel *The 8086 Family Users Manual*, October 1979, order 9800722-03. It covers
unprefixed instructions in the fixed image's Cons procedure (240–250) and GC
body (304–328). It is a source/specification review, not a Lean proof that a
physical processor implements the model. The complete architecture review and
the complete binary theorem remain open.

The PDF hash and acquisition URL are recorded in
`evidence/intel-8086-manual.json`; the source-bound review and page-image hashes
are in `evidence/intel-8086-cons-gc-review.json`. PDF page numbers below are
one-based and differ from printed manual page numbers. Every cited new page
was rendered and visually inspected; OCR was used only to locate the passages.

## Addressing and instruction bytes

PDF 258 (printed 4-19), figure 4-20/table 4-7, defines D=0 as REG being the
source and D=1 as REG being the destination; W=1 selects a word. PDF 259
(4-20), tables 4-8 through 4-10, gives MOD, REG and R/M encodings. The word
register order is AX/CX/DX/BX/SP/BP/SI/DI. MOD=01 has a sign-extended 8-bit
displacement; MOD=10 and MOD=00,R/M=110 use a little-endian 16-bit displacement.
MOD=00,R/M=110 is a direct address, rather than BP. `regOfCode`, `decodeRM`,
`eaOfCode`, `signedByte` and `decodeWordAlu` follow these cases.

PDF 35 (2-12) describes segment:offset addressing and default segments. The
model uses CS for instruction fetch, SS for stack transfers, SS for BP-based
addresses and DS for the other unprefixed memory operands. The actual Cons/GC
memory operands are [DI], [BX+DI] and [DI+4]; they use DS. `physical` shifts
the segment by four bits and represents a 20-bit bus address. Procedure bounds
exclude the word-at-offset-0xffff and bus-boundary cases; this review does not
resolve the behavior of those excluded cases.

| Image offset | Bytes | Decoded action | Intel PDF encoding table |
|---:|---|---|---:|
| 240 | 87 f9 | XCHG CX,DI | 262 |
| 242 | 89 0d | MOV [DI],CX | 261 |
| 244 | 89 01 | MOV [BX+DI],AX | 261 |
| 246 | 8d 4d 04 | LEA CX,[DI+4] | 262 |
| 249 | 97 | XCHG AX,DI | 262 |
| 250 | c3 | near RET | 265 |
| 304 | 39 d7 | CMP DI,DX | 263 |
| 306 | 72 c5 | JB with signed displacement -59 | 265 |
| 308 | ff 31 | PUSH word [BX+DI] | 261 |
| 310 | 8b 3d | MOV DI,[DI] | 261 |
| 312 | e8 f5 ff | near CALL with displacement -11 | 265 |
| 315 | 5f | POP DI | 261 |
| 316 | 50 | PUSH AX | 261 |
| 317 | e8 f0 ff | near CALL with displacement -16 | 265 |
| 320 | 5f | POP DI | 261 |
| 321 | e8 ac ff | near CALL with displacement -84 | 265 |
| 324 | 29 f0 | SUB AX,SI | 263 |
| 326 | 01 d0 | ADD AX,DX | 262 |
| 328 | c3 | near RET | 265 |

The table is checked against the fixed binary bytes and the retained navigation
sites. The Lean `cons_decode_*`/`gc_decode_*` certificates separately check these
bytes with the formal decoder. Navigation disassembly is not used as an axiom.
The opcode table also agrees with the modeled word variants 03/2b/3b; these
additional decoder forms are not claimed to be exercised by this GC body.

## Transfer, stack and control actions

PDF 54–55 (2-31–2-32) describes MOV, PUSH, POP, XCHG and LEA. MOV copies the
source word. XCHG uses both original register values. LEA computes the effective
offset without reading the addressed data. The modeled Cons forms preserve
flags. PUSH decreases SP by two and stores a word through SS; POP DI reads the
old SS:SP word and increases SP by two. PUSH [BX+DI] computes its source using
BX/DI, neither of which is SP. The exceptional PUSH SP and POP SP cases are
outside this procedure review; their presence in the general decoder does not
extend this review's scope.

PDF 67–68 (2-44–2-45) describes near CALL and RET. CALL saves the offset of the
following instruction and adds a signed relative displacement to that offset.
RET loads IP from SS:SP and increases SP by two. Hence the concrete targets are
312+3-11=304, 317+3-16=304 and 321+3-84=240. PDF 68–69 (2-45–2-46) describes
short branches from the following instruction and lists their flag conditions:
JB tests CF; JBE tests CF or ZF; JA tests neither; JE/JNE test ZF/not ZF; JS/JNS
test SF/not SF. Thus 306+2-59=249. The modeled `conditionHolds` matches the
listed conditions, and branches leave flags unchanged.

## Arithmetic and defined status flags

PDF 58–59 (2-35–2-36) describes ADD, SUB, CMP and the six arithmetic flags.
ADD replaces its destination with the word sum; SUB replaces it with the word
difference; CMP updates flags as subtraction and leaves both operands unchanged.
`aluResult`/`execute` implement these actions with 16-bit words.

The model's CF test is carry beyond bit 15 for ADD and unsigned borrow for
SUB/CMP. AF uses carry/borrow at the low nibble. ZF tests the word result for
zero; SF tests bit 15; PF counts even parity in the low eight result bits.
OF detects a changed result sign for equal-sign addition or unequal-sign
subtraction. These formulas match the manual's signed-overflow and status-flag
descriptions. `aluFlags` changes only these six fields; DF, IF and TF are
preserved. No arithmetic flag in this ADD/SUB/CMP subset is undefined. The
`PreservesFlags` predicate excludes arithmetic; the earlier unrestricted flag
claims are retained only in their immutable historical source revisions.

## Remaining obligations

This review does not establish physical execution, prefetch-queue or bus-cycle
semantics, asynchronous interrupts/traps, BIOS correctness, usable RAM coverage,
or general behavior at excluded segment/bus boundaries. Atomic instruction
steps and total RAM are explicit modeling choices; a final theorem needs the
corresponding environment conditions. It does not cover every decoded corner
case, prefixes, every instruction in the image, or the yet-to-be-modeled string,
byte arithmetic and I/O instructions. Recursive GC, forward byte compaction,
whole-procedure resources and evaluator refinement are independent remaining
proof obligations. The architecture-complete and binary-complete status remains
false.
