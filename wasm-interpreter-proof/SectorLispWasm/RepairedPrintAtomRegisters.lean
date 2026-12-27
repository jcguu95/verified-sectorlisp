import SectorLispWasm.RepairedPairedPrintCellTrace

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

private theorem put_character_high (registers : AssemblyPrinter.PrintRegisters) (byte : X86.Byte) :
    3584≤(AssemblyPrinter.putCharacter registers byte).dx.toNat ∧
      (AssemblyPrinter.putCharacter registers byte).dx.toNat<3840 := by
  simp only [AssemblyPrinter.putCharacter,BitVec.toNat_ofNat]
  have range:=byte.isLt
  split <;> omega

private theorem clear_high (word : X86.Word) (low : 3584≤word.toNat) (high : word.toNat<3840) :
    AssemblyPrinter.replaceLow word 0=3584 := by
  have divided : word.toNat/256=14 := by omega
  simp only [AssemblyPrinter.replaceLow,divided]
  rfl

private theorem name_high (name : List X86.Byte) (registers : AssemblyPrinter.PrintRegisters)
    (axLow : 3584≤registers.ax.toNat) (axHigh : registers.ax.toNat<3840)
    (dxLow : 3584≤registers.dx.toNat) (dxHigh : registers.dx.toNat<3840) :
    (AssemblyPrinter.nameRegisters name registers).ax=3584 := by
  induction name generalizing registers with
  | nil => exact clear_high registers.ax axLow axHigh
  | cons byte rest ih =>
    exact ih (AssemblyPrinter.putCharacter registers byte) dxLow dxHigh
      (put_character_high registers byte).1 (put_character_high registers byte).2

/-- Exactly one atom name character leaves incoming DX in AX, followed by silent
AL clearing. No atom/result normalization or heap bound is assumed. -/
theorem name_print_registers_one (byte : X86.Byte) (registers : AssemblyPrinter.PrintRegisters) :
    (AssemblyPrinter.nameRegisters [byte] registers).ax=AssemblyPrinter.replaceLow registers.dx 0 := rfl

/-- Two or more name characters leave AX=0x0e00, independent of BOTH incoming
registers, including arbitrary further bytes and the silent NUL clear. -/
theorem name_print_registers_many (first second : X86.Byte) (rest : List X86.Byte)
    (registers : AssemblyPrinter.PrintRegisters) :
    (AssemblyPrinter.nameRegisters (first::second::rest) registers).ax=3584 := by
  exact name_high rest (AssemblyPrinter.putCharacter (AssemblyPrinter.putCharacter registers first) second)
    (put_character_high registers first).1 (put_character_high registers first).2
    (put_character_high _ second).1 (put_character_high _ second).2

private theorem name_after_character (name : List X86.Byte) (nonempty : name≠[])
    (registers : AssemblyPrinter.PrintRegisters) (byte : X86.Byte) :
    (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers byte)).ax=3584 := by
  cases name with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest =>
    exact name_high rest (AssemblyPrinter.putCharacter (AssemblyPrinter.putCharacter registers byte) first)
      (put_character_high registers byte).1 (put_character_high registers byte).2
      (put_character_high _ first).1 (put_character_high _ first).2

/-- Exact original atom PRINT register computation, retaining the NIL argument
marker and its single CR operation rather than counting CR/LF events. -/
def atomPrintRegisters (arguments : Ptr) (name : List X86.Byte) (environment : Ptr) :
    AssemblyPrinter.PrintRegisters :=
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  AssemblyPrinter.nameRegisters name (if arguments=.atom 0 then AssemblyPrinter.putCharacter initial 13 else initial)

/-- The complete zero/one/many-name AX split. The two short DX-dependent branches
are explicit; all original aliases remain outside this raw register computation. -/
theorem atom_print_registers_ax_cases (arguments : Ptr) (name : List X86.Byte) (environment : Ptr) :
    (atomPrintRegisters arguments name environment).ax=
      if arguments=.atom 0 then
        if name=[] then AssemblyPrinter.replaceLow (X86.encodePtr environment) 0 else 3584
      else match name with
        | [] => 0
        | [_] => AssemblyPrinter.replaceLow (X86.encodePtr environment) 0
        | _::_::_ => 3584 := by
  by_cases empty : arguments=.atom 0
  · simp only [atomPrintRegisters,ite_eq_left empty]
    by_cases nameEmpty : name=[]
    · subst name;simp [AssemblyPrinter.nameRegisters,AssemblyPrinter.putCharacter]
    · rw [ite_eq_right nameEmpty];exact name_after_character name nameEmpty _ 13
  · simp only [atomPrintRegisters,ite_eq_right empty]
    cases name with
    | nil => simp [AssemblyPrinter.nameRegisters,AssemblyPrinter.replaceLow]
    | cons first rest =>
      cases rest with
      | nil => exact name_print_registers_one first _
      | cons second rest => exact name_print_registers_many first second rest _

/-- Static original-name/argument conditions where the raw AX is independent of
the environment. No raw execution or target source is part of this condition. -/
def AtomPrintRegisterStable (arguments : Ptr) (name : List X86.Byte) : Prop :=
  (arguments≠.atom 0 ∧ name=[]) ∨ 2≤name.length ∨ (arguments=.atom 0 ∧ name≠[])

/-- The stable original atomic branches derive equality of source/target AX and
its atomic range for ANY environment change, with no mapped-DX agreement. -/
theorem atom_print_registers_stable {arguments : Ptr} {name : List X86.Byte}
    (stable : AtomPrintRegisterStable arguments name) (left right : Ptr) :
    (atomPrintRegisters arguments name left).ax=(atomPrintRegisters arguments name right).ax ∧
      (atomPrintRegisters arguments name left).ax.toNat<32768 := by
  rcases stable with ⟨different,empty⟩|many|⟨empty,nonempty⟩
  · subst name;simp [atom_print_registers_ax_cases,different,BitVec.toNat_ofNat]
  · cases name with
    | nil => simp at many
    | cons first rest =>
      cases rest with
      | nil => simp at many
      | cons second rest =>
        by_cases empty : arguments=.atom 0
        · simp [atom_print_registers_ax_cases,empty,BitVec.toNat_ofNat]
        · simp [atom_print_registers_ax_cases,empty,BitVec.toNat_ofNat]
  · simp [atom_print_registers_ax_cases,empty,nonempty,BitVec.toNat_ofNat]

/-- Every original finite atomic PRINT argument tree constructs the same name,
requests/cost and its EXACT mapped-environment register result on any target heap.
Zero/one/many names and both argument markers are retained; no target source/run,
returned-width, stable-name or incoming DX agreement is assumed. -/
theorem paired_print_atom_arguments_registers {left right : AssemblyLisp.EvalState}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames} {offset : Nat}
    {arguments environment : Ptr} {out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context left names arguments (.atom offset)
      ⟨28,X86.encodePtr environment⟩ out requests cost) (sigma : Nat → Nat) :
    ∃ name,names offset=some name ∧ out=atomPrintRegisters arguments name environment ∧
      PrintArgumentsCost context right names (mapPtr sigma arguments) (.atom offset)
        ⟨28,X86.encodePtr (mapPtr sigma environment)⟩
        (atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma environment)) requests cost := by
  cases source with
  | empty child =>
    cases child with
    | atom found nonzero =>
      refine ⟨_,found,rfl,?_⟩
      simp [mapPtr,atomPrintRegisters]
      exact .empty (.atom found nonzero)
  | nonempty different child =>
    cases child with
    | atom found nonzero =>
      have mapped : mapPtr sigma arguments≠.atom 0 := by
        cases arguments with
        | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
        | cell index => intro impossible;cases impossible
      refine ⟨_,found,?_,?_⟩
      · simp only [atomPrintRegisters,ite_eq_right different]
      · simp only [atomPrintRegisters,ite_eq_right mapped]
        exact .nonempty mapped (.atom found nonzero)

/-- A live atomic environment makes the complete zero/one/many-name AX
classification atomic, including BOTH short DX-dependent branches. No name
stability or incoming DX agreement is assumed; this is not a whole heap bound. -/
theorem atom_print_registers_atomic_environment_small (arguments : Ptr) (name : List X86.Byte)
    (symbol : Nat) (live : symbol<32768) :
    (atomPrintRegisters arguments name (.atom symbol)).ax.toNat<32768 := by
  have wordSmall : (X86.encodePtr (.atom symbol)).toNat<32768 := by
    simpa only [X86.encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : symbol<65536)] using live
  have clearSmall : (AssemblyPrinter.replaceLow (X86.encodePtr (.atom symbol)) 0).toNat<32768 := by
    simp only [AssemblyPrinter.replaceLow,BitVec.toNat_ofNat]
    have zero : (0 : X86.Byte).toNat=0 := rfl
    rw [zero]
    omega
  rw [atom_print_registers_ax_cases]
  by_cases empty : arguments=.atom 0
  · rw [ite_eq_left empty]
    by_cases nameEmpty : name=[]
    · rw [ite_eq_left nameEmpty];exact clearSmall
    · rw [ite_eq_right nameEmpty];decide
  · rw [ite_eq_right empty]
    cases name with
    | nil => change (0 : X86.Word).toNat<32768;decide
    | cons first rest =>
      cases rest with
      | nil => exact clearSmall
      | cons second rest => change (3584 : X86.Word).toNat<32768;decide

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.name_print_registers_one
#print axioms SectorLisp.WasmBridge.RawGcBoundary.name_print_registers_many
#print axioms SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_ax_cases
#print axioms SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_stable
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_atom_arguments_registers
#print axioms SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_atomic_environment_small
