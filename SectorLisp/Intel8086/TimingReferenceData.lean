import SectorLisp.Intel8086.Instruction

namespace SectorLisp.Intel8086.TimingRows

/-- Literal Table2-21 formulas, not exact elapsed execution time. -/
inductive ClocksExpr where
  | fixed (clocks : Nat)
  | ea (base : Nat)
  | range (minimum maximum : Nat) (usesEA : Bool)
  | conditional (taken notTaken : Nat)
  | shift (base perBit : Nat) (usesEA : Bool)
  | repeat (setup perCompletedIteration : Nat)
  | wait (base perInactiveTest : Nat)
  deriving DecidableEq, Repr

/-- A printed dash is preserved as a source cell, not a theorem that the
CPU performs no device access. TEST memory-immediate demonstrates why. -/
inductive TransfersExpr where
  | blank | fixed (count : Nat) | perIteration (count : Nat)
  deriving DecidableEq, Repr

inductive BytesExpr where
  | notApplicable | fixed (count : Nat) | range (minimum maximum : Nat)
  deriving DecidableEq, Repr

inductive FlagCell where
  | blank | affected | undefined | restored | clear | set
  deriving DecidableEq, Repr

structure FlagEffects where
  overflow : FlagCell
  direction : FlagCell
  interrupt : FlagCell
  trap : FlagCell
  sign : FlagCell
  zero : FlagCell
  auxiliary : FlagCell
  parity : FlagCell
  carry : FlagCell
  deriving DecidableEq, Repr

inductive DocumentaryConflict where
  | aamBytes | daaOverflow | shiftFlags | testMemoryTransfers
  | repeatPrefixComposition | intoNotTakenTransfers | intLongThree
  deriving DecidableEq, Repr

structure TwoReadings where
  tableReading : String
  otherReading : String
  tablePDFPages : List Nat
  otherPDFPages : List Nat

/-- Preserve both readings. Selecting an authority needs a separately named
scope; this data is not an assertion that contradictory statements agree. -/
def conflictReadings : DocumentaryConflict → TwoReadings
  | .aamBytes => ⟨"AAM bytes=1", "AAM D4 0A encoding consumes2bytes", [74], [263, 273]⟩
  | .daaOverflow => ⟨"DAA OF affected X", "DAA prose OF undefined U", [77], [59]⟩
  | .shiftFlags => ⟨"SAL/SHL and SHR flags onlyOF/CF X; SZAP blank",
      "All shifts updateSZP; AFundefined; multi-bitOFundefined", [88,89], [62]⟩
  | .testMemoryTransfers => ⟨"TEST memory,immediate transfers dash",
      "TEST requires reading actual memory operand; other memoryTEST row transfer1", [90], [61,90]⟩
  | .repeatPrefixComposition => ⟨"REP prefix2clocks; repeatedstrings9+periteration",
      "No certified composition rule yet; do not double-charge prefix/setup", [84,86,87,89], [64,65]⟩
  | .intoNotTakenTransfers => ⟨"INTO53or4clocks but transfers5",
      "When OFclear, INTO does not enter handler or perform interrupt stack/vector accesses", [79], [69,70]⟩
  | .intLongThree => ⟨"INT type3 row52clocks/1byte",
      "CD03 is a two-byte INT3encoding; CC is the one-byte form", [79], [266,272]⟩

inductive Family where
  | AAA
  | AAD
  | AAM
  | AAS
  | ADC
  | ADD
  | AND
  | CALL
  | CBW
  | CLC
  | CLD
  | CLI
  | CMC
  | CMP
  | CMPS
  | CWD
  | DAA
  | DAS
  | DEC
  | DIV
  | ESC
  | HLT
  | IDIV
  | IMUL
  | IN
  | INC
  | INT
  | INTR
  | INTO
  | IRET
  | JA
  | JAE
  | JB
  | JBE
  | JC
  | JCXZ
  | JE
  | JG
  | JGE
  | JL
  | JLE
  | JMP
  | JNC
  | JNE
  | JNO
  | JNP
  | JNS
  | JO
  | JP
  | JS
  | LAHF
  | LDS
  | LEA
  | LES
  | LOCK
  | LODS
  | LOOP
  | LOOPE
  | LOOPNE
  | NMI
  | MOV
  | MOVS
  | MOVSB_MOVSW
  | MUL
  | NEG
  | NOP
  | NOT
  | OR
  | OUT
  | POP
  | POPF
  | PUSH
  | PUSHF
  | RCL
  | RCR
  | REP
  | REPE_REPZ
  | REPNE_REPNZ
  | RET
  | ROL
  | ROR
  | SAHF
  | SAL_SHL
  | SAR
  | SBB
  | SCAS
  | SEGMENT
  | SHR
  | SINGLE_STEP
  | STC
  | STD
  | STI
  | STOS
  | SUB
  | TEST
  | WAIT
  | XCHG
  | XLAT
  | XOR
  deriving DecidableEq, Repr

inductive Form where
  | no_operands
  | register_register
  | register_memory
  | memory_register
  | register_immediate
  | memory_immediate
  | accumulator_immediate
  | near_proc
  | far_proc
  | memptr16
  | regptr16
  | memptr32
  | string
  | repeat_string
  | reg16
  | reg8
  | memory
  | mem8
  | mem16
  | immediate_memory
  | immediate_register
  | accumulator_immed8
  | accumulator_DX
  | immed8_type_3_short_opcode
  | immed8_type_3_long_opcode
  | short_label
  | near_label
  | far_label
  | reg16_mem32
  | reg16_mem16
  | memory_accumulator_moffs
  | accumulator_memory_moffs
  | seg_reg_reg16
  | seg_reg_mem16
  | reg16_seg_reg
  | memory_seg_reg
  | register
  | immed8_accumulator
  | DX_accumulator
  | seg_reg_CS_illegal
  | seg_reg_CS_legal
  | register_1
  | register_CL
  | memory_1
  | memory_CL
  | intra_segment_no_pop
  | intra_segment_pop
  | inter_segment_no_pop
  | inter_segment_pop
  | accumulator_reg16_short_encoding
  | register_register_modrm
  | source_table
  deriving DecidableEq, Repr

inductive RowId where
  | row000
  | row001
  | row002
  | row003
  | row004
  | row005
  | row006
  | row007
  | row008
  | row009
  | row010
  | row011
  | row012
  | row013
  | row014
  | row015
  | row016
  | row017
  | row018
  | row019
  | row020
  | row021
  | row022
  | row023
  | row024
  | row025
  | row026
  | row027
  | row028
  | row029
  | row030
  | row031
  | row032
  | row033
  | row034
  | row035
  | row036
  | row037
  | row038
  | row039
  | row040
  | row041
  | row042
  | row043
  | row044
  | row045
  | row046
  | row047
  | row048
  | row049
  | row050
  | row051
  | row052
  | row053
  | row054
  | row055
  | row056
  | row057
  | row058
  | row059
  | row060
  | row061
  | row062
  | row063
  | row064
  | row065
  | row066
  | row067
  | row068
  | row069
  | row070
  | row071
  | row072
  | row073
  | row074
  | row075
  | row076
  | row077
  | row078
  | row079
  | row080
  | row081
  | row082
  | row083
  | row084
  | row085
  | row086
  | row087
  | row088
  | row089
  | row090
  | row091
  | row092
  | row093
  | row094
  | row095
  | row096
  | row097
  | row098
  | row099
  | row100
  | row101
  | row102
  | row103
  | row104
  | row105
  | row106
  | row107
  | row108
  | row109
  | row110
  | row111
  | row112
  | row113
  | row114
  | row115
  | row116
  | row117
  | row118
  | row119
  | row120
  | row121
  | row122
  | row123
  | row124
  | row125
  | row126
  | row127
  | row128
  | row129
  | row130
  | row131
  | row132
  | row133
  | row134
  | row135
  | row136
  | row137
  | row138
  | row139
  | row140
  | row141
  | row142
  | row143
  | row144
  | row145
  | row146
  | row147
  | row148
  | row149
  | row150
  | row151
  | row152
  | row153
  | row154
  | row155
  | row156
  | row157
  | row158
  | row159
  | row160
  | row161
  | row162
  | row163
  | row164
  | row165
  | row166
  | row167
  | row168
  | row169
  | row170
  | row171
  | row172
  | row173
  | row174
  | row175
  | row176
  | row177
  | row178
  | row179
  | row180
  | row181
  | row182
  | row183
  | row184
  | row185
  | row186
  | row187
  | row188
  | row189
  | row190
  | row191
  | row192
  | row193
  | row194
  | row195
  | row196
  | row197
  | row198
  | row199
  | row200
  | row201
  | row202
  | row203
  | row204
  | row205
  | row206
  | row207
  | row208
  | row209
  | row210
  | row211
  | row212
  | row213
  | row214
  | row215
  | row216
  | row217
  | row218
  | row219
  deriving DecidableEq, Repr

structure ReferenceRow where
  id : RowId
  family : Family
  form : Form
  clocks : ClocksExpr
  transfers : TransfersExpr
  bytes : BytesExpr
  flags : FlagEffects
  pdfPage : Nat
  pageBodySHA256 : String
  visualSHA256 : String
  conflicts : List DocumentaryConflict
  flagFootnote : String

/-- All220 printed source rows, including aliases and conflicted cells.
Native elaboration and semantic correspondence are separate obligations. -/
def reference : RowId → ReferenceRow
  | .row000 =>
      ⟨.row000, .AAA, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .affected, .undefined, .affected⟩, 74, "a53a5d4d2797e76659a963214795885deeb00d7ee2f2ca64ce08228c128234cf",
        "ec6582ac871c1c88ba9e519befaf496935342705d107d47f2c3131e4182e4929", [], ""⟩
  | .row001 =>
      ⟨.row001, .AAD, .no_operands, .fixed 60, .blank, .fixed 2,
        ⟨.undefined, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .undefined⟩, 74, "a53a5d4d2797e76659a963214795885deeb00d7ee2f2ca64ce08228c128234cf",
        "ec6582ac871c1c88ba9e519befaf496935342705d107d47f2c3131e4182e4929", [], ""⟩
  | .row002 =>
      ⟨.row002, .AAM, .no_operands, .fixed 83, .blank, .fixed 1,
        ⟨.undefined, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .undefined⟩, 74, "a53a5d4d2797e76659a963214795885deeb00d7ee2f2ca64ce08228c128234cf",
        "ec6582ac871c1c88ba9e519befaf496935342705d107d47f2c3131e4182e4929", [.aamBytes], ""⟩
  | .row003 =>
      ⟨.row003, .AAS, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .affected, .undefined, .affected⟩, 74, "a53a5d4d2797e76659a963214795885deeb00d7ee2f2ca64ce08228c128234cf",
        "ec6582ac871c1c88ba9e519befaf496935342705d107d47f2c3131e4182e4929", [], ""⟩
  | .row004 =>
      ⟨.row004, .ADC, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row005 =>
      ⟨.row005, .ADC, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row006 =>
      ⟨.row006, .ADC, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row007 =>
      ⟨.row007, .ADC, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row008 =>
      ⟨.row008, .ADC, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row009 =>
      ⟨.row009, .ADC, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row010 =>
      ⟨.row010, .ADD, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row011 =>
      ⟨.row011, .ADD, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row012 =>
      ⟨.row012, .ADD, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row013 =>
      ⟨.row013, .ADD, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row014 =>
      ⟨.row014, .ADD, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row015 =>
      ⟨.row015, .ADD, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row016 =>
      ⟨.row016, .AND, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row017 =>
      ⟨.row017, .AND, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row018 =>
      ⟨.row018, .AND, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row019 =>
      ⟨.row019, .AND, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row020 =>
      ⟨.row020, .AND, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row021 =>
      ⟨.row021, .AND, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row022 =>
      ⟨.row022, .CALL, .near_proc, .fixed 19, .fixed 1, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row023 =>
      ⟨.row023, .CALL, .far_proc, .fixed 28, .fixed 2, .fixed 5,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row024 =>
      ⟨.row024, .CALL, .memptr16, .ea 21, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row025 =>
      ⟨.row025, .CALL, .regptr16, .fixed 16, .fixed 1, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row026 =>
      ⟨.row026, .CALL, .memptr32, .ea 37, .fixed 4, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row027 =>
      ⟨.row027, .CBW, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 75, "bbfc390a80620476682f413d7be1950e0a566d2c7c7ea965f960d73f1dbdaf50",
        "5958362f0f6ec9d516e2db2cc8afa6af66df6674d88d908ebb6ce1521108dde8", [], ""⟩
  | .row028 =>
      ⟨.row028, .CLC, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .clear⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row029 =>
      ⟨.row029, .CLD, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .clear, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row030 =>
      ⟨.row030, .CLI, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .clear, .blank, .blank, .blank, .blank, .blank, .blank⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row031 =>
      ⟨.row031, .CMC, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row032 =>
      ⟨.row032, .CMP, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row033 =>
      ⟨.row033, .CMP, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row034 =>
      ⟨.row034, .CMP, .memory_register, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row035 =>
      ⟨.row035, .CMP, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row036 =>
      ⟨.row036, .CMP, .memory_immediate, .ea 10, .fixed 1, .range 3 6,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row037 =>
      ⟨.row037, .CMP, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row038 =>
      ⟨.row038, .CMPS, .string, .fixed 22, .fixed 2, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [], ""⟩
  | .row039 =>
      ⟨.row039, .CMPS, .repeat_string, .repeat 9 22, .perIteration 2, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 76, "fb47b42404d0e478208d43caab00c33ff370ec47f142efc1efafad83f6880746",
        "f4f2461f5c09b8374bd1365a24264ebfe92d9ca5df14563499dde2288b9b59c1", [.repeatPrefixComposition], ""⟩
  | .row040 =>
      ⟨.row040, .CWD, .no_operands, .fixed 5, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row041 =>
      ⟨.row041, .DAA, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [.daaOverflow], ""⟩
  | .row042 =>
      ⟨.row042, .DAS, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.undefined, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row043 =>
      ⟨.row043, .DEC, .reg16, .fixed 2, .blank, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row044 =>
      ⟨.row044, .DEC, .reg8, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row045 =>
      ⟨.row045, .DEC, .memory, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row046 =>
      ⟨.row046, .DIV, .reg8, .range 80 90 false, .blank, .fixed 2,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row047 =>
      ⟨.row047, .DIV, .reg16, .range 144 162 false, .blank, .fixed 2,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row048 =>
      ⟨.row048, .DIV, .mem8, .range 86 96 true, .fixed 1, .range 2 4,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row049 =>
      ⟨.row049, .DIV, .mem16, .range 150 168 true, .fixed 1, .range 2 4,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row050 =>
      ⟨.row050, .ESC, .immediate_memory, .ea 8, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row051 =>
      ⟨.row051, .ESC, .immediate_register, .fixed 2, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 77, "c0c70f7b698ef29a7111395ac40719739e085d4951c90c3117d00ed2452e9225",
        "459052082ddbc1bf98a8790321895069898965811523329af0ec153b25042fec", [], ""⟩
  | .row052 =>
      ⟨.row052, .HLT, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row053 =>
      ⟨.row053, .IDIV, .reg8, .range 101 112 false, .blank, .fixed 2,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row054 =>
      ⟨.row054, .IDIV, .reg16, .range 165 184 false, .blank, .fixed 2,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row055 =>
      ⟨.row055, .IDIV, .mem8, .range 107 118 true, .fixed 1, .range 2 4,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row056 =>
      ⟨.row056, .IDIV, .mem16, .range 171 190 true, .fixed 1, .range 2 4,
        ⟨.undefined, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .undefined⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row057 =>
      ⟨.row057, .IMUL, .reg8, .range 80 98 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row058 =>
      ⟨.row058, .IMUL, .reg16, .range 128 154 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row059 =>
      ⟨.row059, .IMUL, .mem8, .range 86 104 true, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row060 =>
      ⟨.row060, .IMUL, .mem16, .range 134 160 true, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row061 =>
      ⟨.row061, .IN, .accumulator_immed8, .fixed 10, .fixed 1, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row062 =>
      ⟨.row062, .IN, .accumulator_DX, .fixed 8, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row063 =>
      ⟨.row063, .INC, .reg16, .fixed 2, .blank, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row064 =>
      ⟨.row064, .INC, .reg8, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row065 =>
      ⟨.row065, .INC, .memory, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .blank⟩, 78, "893a747ecc998a6e97833718c14a3b47f05ed778eb77ad9bc2c6d169f1c1fd21",
        "42bcf3b8f3c53f7246f975ca5154140cd1f65d136b89873a7d3730091bd00679", [], ""⟩
  | .row066 =>
      ⟨.row066, .INT, .immed8_type_3_short_opcode, .fixed 52, .fixed 5, .fixed 1,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row067 =>
      ⟨.row067, .INT, .immed8_type_3_long_opcode, .fixed 51, .fixed 5, .fixed 2,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row068 =>
      ⟨.row068, .INTR, .no_operands, .fixed 61, .fixed 7, .notApplicable,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row069 =>
      ⟨.row069, .INTO, .no_operands, .conditional 53 4, .fixed 5, .fixed 1,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [.intoNotTakenTransfers], ""⟩
  | .row070 =>
      ⟨.row070, .IRET, .no_operands, .fixed 24, .fixed 3, .fixed 1,
        ⟨.restored, .restored, .restored, .restored, .restored, .restored, .restored, .restored, .restored⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row071 =>
      ⟨.row071, .JA, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row072 =>
      ⟨.row072, .JAE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row073 =>
      ⟨.row073, .JB, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 79, "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5",
        "f0c3cbfae5e1f9e38df42d64dce50f04364ac8f43645c21dd0aeccb8168a943c", [], ""⟩
  | .row074 =>
      ⟨.row074, .JBE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row075 =>
      ⟨.row075, .JC, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row076 =>
      ⟨.row076, .JCXZ, .short_label, .conditional 18 6, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row077 =>
      ⟨.row077, .JE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row078 =>
      ⟨.row078, .JG, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row079 =>
      ⟨.row079, .JGE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row080 =>
      ⟨.row080, .JL, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 80, "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182",
        "2e318e2a54093369d2e4632d305f67e24721de86f19479a33942bf88885e843d", [], ""⟩
  | .row081 =>
      ⟨.row081, .JLE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row082 =>
      ⟨.row082, .JMP, .short_label, .fixed 15, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row083 =>
      ⟨.row083, .JMP, .near_label, .fixed 15, .blank, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row084 =>
      ⟨.row084, .JMP, .far_label, .fixed 15, .blank, .fixed 5,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row085 =>
      ⟨.row085, .JMP, .memptr16, .ea 18, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row086 =>
      ⟨.row086, .JMP, .regptr16, .fixed 11, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row087 =>
      ⟨.row087, .JMP, .memptr32, .ea 24, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row088 =>
      ⟨.row088, .JNC, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row089 =>
      ⟨.row089, .JNE, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row090 =>
      ⟨.row090, .JNO, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row091 =>
      ⟨.row091, .JNP, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row092 =>
      ⟨.row092, .JNS, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 81, "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af",
        "f621463eeba6ec6edf6ac0b032162ee4c3f4b3d59d8acf2f0f7fa4851ad2f397", [], ""⟩
  | .row093 =>
      ⟨.row093, .JO, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row094 =>
      ⟨.row094, .JP, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row095 =>
      ⟨.row095, .JS, .short_label, .conditional 16 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row096 =>
      ⟨.row096, .LAHF, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row097 =>
      ⟨.row097, .LDS, .reg16_mem32, .ea 16, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row098 =>
      ⟨.row098, .LEA, .reg16_mem16, .ea 2, .blank, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row099 =>
      ⟨.row099, .LES, .reg16_mem32, .ea 16, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 82, "c2c5274d725f2b814ff75069320cd626a5d812100c1ac147e01692e2e392ee46",
        "ee07b2f4a62a4513fb54cf180c6499a68a395ff4f8115e8cf4b5cbaaae8a9627", [], ""⟩
  | .row100 =>
      ⟨.row100, .LOCK, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row101 =>
      ⟨.row101, .LODS, .string, .fixed 12, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row102 =>
      ⟨.row102, .LODS, .repeat_string, .repeat 9 13, .perIteration 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [.repeatPrefixComposition], ""⟩
  | .row103 =>
      ⟨.row103, .LOOP, .short_label, .conditional 17 5, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row104 =>
      ⟨.row104, .LOOPE, .short_label, .conditional 18 6, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row105 =>
      ⟨.row105, .LOOPNE, .short_label, .conditional 19 5, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row106 =>
      ⟨.row106, .NMI, .no_operands, .fixed 50, .fixed 5, .notApplicable,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 83, "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15",
        "8f18b7e1f477cf392daf5cdf67c043b39b30d40d3479cfa8d07219f6e980b30a", [], ""⟩
  | .row107 =>
      ⟨.row107, .MOV, .memory_accumulator_moffs, .fixed 10, .fixed 1, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row108 =>
      ⟨.row108, .MOV, .accumulator_memory_moffs, .fixed 10, .fixed 1, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row109 =>
      ⟨.row109, .MOV, .register_register, .fixed 2, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row110 =>
      ⟨.row110, .MOV, .register_memory, .ea 8, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row111 =>
      ⟨.row111, .MOV, .memory_register, .ea 9, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row112 =>
      ⟨.row112, .MOV, .register_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row113 =>
      ⟨.row113, .MOV, .memory_immediate, .ea 10, .fixed 1, .range 3 6,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row114 =>
      ⟨.row114, .MOV, .seg_reg_reg16, .fixed 2, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row115 =>
      ⟨.row115, .MOV, .seg_reg_mem16, .ea 8, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row116 =>
      ⟨.row116, .MOV, .reg16_seg_reg, .fixed 2, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row117 =>
      ⟨.row117, .MOV, .memory_seg_reg, .ea 9, .fixed 1, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row118 =>
      ⟨.row118, .MOVS, .string, .fixed 18, .fixed 2, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row119 =>
      ⟨.row119, .MOVS, .repeat_string, .repeat 9 17, .perIteration 2, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [.repeatPrefixComposition], ""⟩
  | .row120 =>
      ⟨.row120, .MOVSB_MOVSW, .string, .fixed 18, .fixed 2, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row121 =>
      ⟨.row121, .MOVSB_MOVSW, .repeat_string, .repeat 9 17, .perIteration 2, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [.repeatPrefixComposition], ""⟩
  | .row122 =>
      ⟨.row122, .MUL, .reg8, .range 70 77 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row123 =>
      ⟨.row123, .MUL, .reg16, .range 118 133 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row124 =>
      ⟨.row124, .MUL, .mem8, .range 76 83 true, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row125 =>
      ⟨.row125, .MUL, .mem16, .range 124 139 true, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .undefined, .undefined, .undefined, .undefined, .affected⟩, 84, "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7",
        "46eb95f1797cec3740d79c299436f9c277dbd1851bebdc12b74fe4119be4742d", [], ""⟩
  | .row126 =>
      ⟨.row126, .NEG, .register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .set⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], "CF=0 ifdestination=0, otherwise1"⟩
  | .row127 =>
      ⟨.row127, .NEG, .memory, .ea 16, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .set⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], "CF=0 ifdestination=0, otherwise1"⟩
  | .row128 =>
      ⟨.row128, .NOP, .no_operands, .fixed 3, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row129 =>
      ⟨.row129, .NOT, .register, .fixed 3, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row130 =>
      ⟨.row130, .NOT, .memory, .ea 16, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row131 =>
      ⟨.row131, .OR, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row132 =>
      ⟨.row132, .OR, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row133 =>
      ⟨.row133, .OR, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row134 =>
      ⟨.row134, .OR, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row135 =>
      ⟨.row135, .OR, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row136 =>
      ⟨.row136, .OR, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row137 =>
      ⟨.row137, .OUT, .immed8_accumulator, .fixed 10, .fixed 1, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row138 =>
      ⟨.row138, .OUT, .DX_accumulator, .fixed 8, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row139 =>
      ⟨.row139, .POP, .register, .fixed 8, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row140 =>
      ⟨.row140, .POP, .seg_reg_CS_illegal, .fixed 8, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row141 =>
      ⟨.row141, .POP, .memory, .ea 17, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 85, "a7b277d5634eabfc3eebf7e538fa566ee762f96033199078610b0f584857ccd2",
        "14ca000d7922673172de37cd73450657d2d453f16a7a2102ab071cf0f5dabdc4", [], ""⟩
  | .row142 =>
      ⟨.row142, .POPF, .no_operands, .fixed 8, .fixed 1, .fixed 1,
        ⟨.restored, .restored, .restored, .restored, .restored, .restored, .restored, .restored, .restored⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row143 =>
      ⟨.row143, .PUSH, .register, .fixed 11, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row144 =>
      ⟨.row144, .PUSH, .seg_reg_CS_legal, .fixed 10, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row145 =>
      ⟨.row145, .PUSH, .memory, .ea 16, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row146 =>
      ⟨.row146, .PUSHF, .no_operands, .fixed 10, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row147 =>
      ⟨.row147, .RCL, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row148 =>
      ⟨.row148, .RCL, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row149 =>
      ⟨.row149, .RCL, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row150 =>
      ⟨.row150, .RCL, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row151 =>
      ⟨.row151, .RCR, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row152 =>
      ⟨.row152, .RCR, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row153 =>
      ⟨.row153, .RCR, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row154 =>
      ⟨.row154, .RCR, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [], ""⟩
  | .row155 =>
      ⟨.row155, .REP, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 86, "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6",
        "017fbc8914b1551d92254471745260c8ad5315414049ca84e5324f81d761aada", [.repeatPrefixComposition], ""⟩
  | .row156 =>
      ⟨.row156, .REPE_REPZ, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [.repeatPrefixComposition], ""⟩
  | .row157 =>
      ⟨.row157, .REPNE_REPNZ, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [.repeatPrefixComposition], ""⟩
  | .row158 =>
      ⟨.row158, .RET, .intra_segment_no_pop, .fixed 8, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row159 =>
      ⟨.row159, .RET, .intra_segment_pop, .fixed 12, .fixed 1, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row160 =>
      ⟨.row160, .RET, .inter_segment_no_pop, .fixed 18, .fixed 2, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row161 =>
      ⟨.row161, .RET, .inter_segment_pop, .fixed 17, .fixed 2, .fixed 3,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row162 =>
      ⟨.row162, .ROL, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row163 =>
      ⟨.row163, .ROL, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row164 =>
      ⟨.row164, .ROL, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row165 =>
      ⟨.row165, .ROL, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row166 =>
      ⟨.row166, .ROR, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row167 =>
      ⟨.row167, .ROR, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row168 =>
      ⟨.row168, .ROR, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row169 =>
      ⟨.row169, .ROR, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row170 =>
      ⟨.row170, .SAHF, .no_operands, .fixed 4, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .restored, .restored, .restored, .restored, .restored⟩, 87, "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62",
        "89cb94eafaa7a6d906fa84f3368f336c17c778818c349f972884f96987e4009f", [], ""⟩
  | .row171 =>
      ⟨.row171, .SAL_SHL, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [.shiftFlags], ""⟩
  | .row172 =>
      ⟨.row172, .SAL_SHL, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [.shiftFlags], ""⟩
  | .row173 =>
      ⟨.row173, .SAL_SHL, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [.shiftFlags], ""⟩
  | .row174 =>
      ⟨.row174, .SAL_SHL, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [.shiftFlags], ""⟩
  | .row175 =>
      ⟨.row175, .SAR, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row176 =>
      ⟨.row176, .SAR, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row177 =>
      ⟨.row177, .SAR, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row178 =>
      ⟨.row178, .SAR, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row179 =>
      ⟨.row179, .SBB, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row180 =>
      ⟨.row180, .SBB, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row181 =>
      ⟨.row181, .SBB, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row182 =>
      ⟨.row182, .SBB, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row183 =>
      ⟨.row183, .SBB, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row184 =>
      ⟨.row184, .SBB, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row185 =>
      ⟨.row185, .SCAS, .string, .fixed 15, .fixed 1, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row186 =>
      ⟨.row186, .SCAS, .repeat_string, .repeat 9 15, .perIteration 1, .fixed 1,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [.repeatPrefixComposition], ""⟩
  | .row187 =>
      ⟨.row187, .SEGMENT, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 88, "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e",
        "79992e5e0864865148e96605dadf4b25bb004624baa7a41a68a7b6d7dc2dadd4", [], ""⟩
  | .row188 =>
      ⟨.row188, .SHR, .register_1, .fixed 2, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [.shiftFlags], ""⟩
  | .row189 =>
      ⟨.row189, .SHR, .register_CL, .shift 8 4 false, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [.shiftFlags], ""⟩
  | .row190 =>
      ⟨.row190, .SHR, .memory_1, .ea 15, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [.shiftFlags], ""⟩
  | .row191 =>
      ⟨.row191, .SHR, .memory_CL, .shift 20 4 true, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .affected⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [.shiftFlags], ""⟩
  | .row192 =>
      ⟨.row192, .SINGLE_STEP, .no_operands, .fixed 50, .fixed 5, .notApplicable,
        ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [], ""⟩
  | .row193 =>
      ⟨.row193, .STC, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .set⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [], ""⟩
  | .row194 =>
      ⟨.row194, .STD, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .set, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [], ""⟩
  | .row195 =>
      ⟨.row195, .STI, .no_operands, .fixed 2, .blank, .fixed 1,
        ⟨.blank, .blank, .set, .blank, .blank, .blank, .blank, .blank, .blank⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [], ""⟩
  | .row196 =>
      ⟨.row196, .STOS, .string, .fixed 11, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [], ""⟩
  | .row197 =>
      ⟨.row197, .STOS, .repeat_string, .repeat 9 10, .perIteration 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 89, "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33",
        "378f0e5c4ad91d376c383ddb42dca8799f3d86566122b82d19fb157bc171baac", [.repeatPrefixComposition], ""⟩
  | .row198 =>
      ⟨.row198, .SUB, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row199 =>
      ⟨.row199, .SUB, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row200 =>
      ⟨.row200, .SUB, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row201 =>
      ⟨.row201, .SUB, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row202 =>
      ⟨.row202, .SUB, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row203 =>
      ⟨.row203, .SUB, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.affected, .blank, .blank, .blank, .affected, .affected, .affected, .affected, .affected⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row204 =>
      ⟨.row204, .TEST, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row205 =>
      ⟨.row205, .TEST, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row206 =>
      ⟨.row206, .TEST, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row207 =>
      ⟨.row207, .TEST, .register_immediate, .fixed 5, .blank, .range 3 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row208 =>
      ⟨.row208, .TEST, .memory_immediate, .ea 11, .blank, .range 3 6,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [.testMemoryTransfers], ""⟩
  | .row209 =>
      ⟨.row209, .WAIT, .no_operands, .wait 3 5, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row210 =>
      ⟨.row210, .XCHG, .accumulator_reg16_short_encoding, .fixed 3, .blank, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row211 =>
      ⟨.row211, .XCHG, .memory_register, .ea 17, .fixed 2, .range 2 4,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row212 =>
      ⟨.row212, .XCHG, .register_register_modrm, .fixed 4, .blank, .fixed 2,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row213 =>
      ⟨.row213, .XLAT, .source_table, .fixed 11, .fixed 1, .fixed 1,
        ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩, 90, "ff5dcad9ea4fab17800f9f9acb1328eb995cb30944124e410a6b96a328c5adf4",
        "8e1c183b984bd746ad26f46fc2fb93a04edae0864907fff0879eeba7b1538bda", [], ""⟩
  | .row214 =>
      ⟨.row214, .XOR, .register_register, .fixed 3, .blank, .fixed 2,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩
  | .row215 =>
      ⟨.row215, .XOR, .register_memory, .ea 9, .fixed 1, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩
  | .row216 =>
      ⟨.row216, .XOR, .memory_register, .ea 16, .fixed 2, .range 2 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩
  | .row217 =>
      ⟨.row217, .XOR, .register_immediate, .fixed 4, .blank, .range 3 4,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩
  | .row218 =>
      ⟨.row218, .XOR, .memory_immediate, .ea 17, .fixed 2, .range 3 6,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩
  | .row219 =>
      ⟨.row219, .XOR, .accumulator_immediate, .fixed 4, .blank, .range 2 3,
        ⟨.clear, .blank, .blank, .blank, .affected, .affected, .undefined, .affected, .clear⟩, 91, "c8821def9eedde71927ca192b56ff6441e08659e224ad4b73241b7e06b53d427",
        "80482c099d1d9afe997b7808d944866ee58a9693c2fe1676a74bfb86dd0f7594", [], ""⟩

def findReference (family : Family) (form : Form) : Option ReferenceRow :=
  let candidates : List RowId := [
    .row000, .row001, .row002, .row003, .row004, .row005, .row006, .row007, .row008, .row009, .row010, .row011,
    .row012, .row013, .row014, .row015, .row016, .row017, .row018, .row019, .row020, .row021, .row022, .row023,
    .row024, .row025, .row026, .row027, .row028, .row029, .row030, .row031, .row032, .row033, .row034, .row035,
    .row036, .row037, .row038, .row039, .row040, .row041, .row042, .row043, .row044, .row045, .row046, .row047,
    .row048, .row049, .row050, .row051, .row052, .row053, .row054, .row055, .row056, .row057, .row058, .row059,
    .row060, .row061, .row062, .row063, .row064, .row065, .row066, .row067, .row068, .row069, .row070, .row071,
    .row072, .row073, .row074, .row075, .row076, .row077, .row078, .row079, .row080, .row081, .row082, .row083,
    .row084, .row085, .row086, .row087, .row088, .row089, .row090, .row091, .row092, .row093, .row094, .row095,
    .row096, .row097, .row098, .row099, .row100, .row101, .row102, .row103, .row104, .row105, .row106, .row107,
    .row108, .row109, .row110, .row111, .row112, .row113, .row114, .row115, .row116, .row117, .row118, .row119,
    .row120, .row121, .row122, .row123, .row124, .row125, .row126, .row127, .row128, .row129, .row130, .row131,
    .row132, .row133, .row134, .row135, .row136, .row137, .row138, .row139, .row140, .row141, .row142, .row143,
    .row144, .row145, .row146, .row147, .row148, .row149, .row150, .row151, .row152, .row153, .row154, .row155,
    .row156, .row157, .row158, .row159, .row160, .row161, .row162, .row163, .row164, .row165, .row166, .row167,
    .row168, .row169, .row170, .row171, .row172, .row173, .row174, .row175, .row176, .row177, .row178, .row179,
    .row180, .row181, .row182, .row183, .row184, .row185, .row186, .row187, .row188, .row189, .row190, .row191,
    .row192, .row193, .row194, .row195, .row196, .row197, .row198, .row199, .row200, .row201, .row202, .row203,
    .row204, .row205, .row206, .row207, .row208, .row209, .row210, .row211, .row212, .row213, .row214, .row215,
    .row216, .row217, .row218, .row219]
  (candidates.find? (fun id =>
    (reference id).family == family && (reference id).form == form)).map reference

/-- Inspection-only finite source domain. The operational lookup receives
actualbytes and derives family/form itself; it never takes a caller's base. -/
def referenceRowCount : Nat := 220

end SectorLisp.Intel8086.TimingRows
