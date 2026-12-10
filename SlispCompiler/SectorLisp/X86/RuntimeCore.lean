import SectorLisp.X86.LogicCore
import SectorLisp.X86.ByteData

namespace SectorLisp.X86.RuntimeCore

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

inductive ByteSource where
  | location : ByteLocation → ByteSource
  | immediate : Byte → ByteSource
  deriving DecidableEq, Repr

def readByteSource (st : State) : ByteSource → Byte
  | .location location => readByteLocation st location
  | .immediate value => value

/-- This layer adds the remaining non-BIOS operand/transfer forms used by the
fixed image. INT and BIOS effects still require an explicit environment model.
No successful instruction or Lisp result is part of the instruction data. -/
inductive Instruction where
  | base : LogicCore.Instruction → Instruction
  | moveByte (destination : ByteLocation) (source : ByteSource)
  | moveWordImmediate (destination : Reg) (value : Word)
  | compareWordImmediate (destination : Reg) (value : Word)
  | aluByte (operation : ByteAluOperation) (destination : ByteLocation) (source : ByteSource)
  | jumpRelative (displacement : Word)
  | jumpFar (offset segment : Word)
  | pushSegment (source : Segment)
  | popSegment (destination : Segment)
  deriving DecidableEq, Repr

def decodeByteMove (direction : Bool) (modrm : Nat) (tail : List Nat) :
    Option (Instruction × Nat) := do
  let (rm,extra) ← decodeByteRM modrm tail
  let register := ByteLocation.reg (byteRegOfCode (modrm/8))
  pure (.moveByte (if direction then register else rm)
    (.location (if direction then rm else register)),2+extra)

def decodeByteAlu (operation : ByteAluOperation) (direction : Bool)
    (modrm : Nat) (tail : List Nat) : Option (Instruction × Nat) := do
  let (rm,extra) ← decodeByteRM modrm tail
  let register := ByteLocation.reg (byteRegOfCode (modrm/8))
  pure (.aluByte operation (if direction then register else rm)
    (.location (if direction then rm else register)),2+extra)

def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match LogicCore.decode bytes with
  | some (instruction,length) => some (.base instruction,length)
  | none => match bytes with
    | 0x88 :: modrm :: tail => decodeByteMove false modrm tail
    | 0x8a :: modrm :: tail => decodeByteMove true modrm tail
    | 0x00 :: modrm :: tail => decodeByteAlu .add false modrm tail
    | 0x02 :: modrm :: tail => decodeByteAlu .add true modrm tail
    | 0x38 :: modrm :: tail => decodeByteAlu .cmp false modrm tail
    | 0x3a :: modrm :: tail => decodeByteAlu .cmp true modrm tail
    | 0x80 :: modrm :: tail => if modrm/8%8=7 then do
        let (destination,extra) ← decodeByteRM modrm tail
        let value ← tail[extra]?
        pure (.aluByte .cmp destination (.immediate (BitVec.ofNat 8 value)),3+extra)
        else none
    | 0x3d :: low :: high :: _ =>
        some (.compareWordImmediate .ax (BitVec.ofNat 16 (low+256*high)),3)
    | 0xeb :: displacement :: _ => some (.jumpRelative (signedByte displacement),2)
    | 0xe9 :: low :: high :: _ => some (.jumpRelative (BitVec.ofNat 16 (low+256*high)),3)
    | 0xea :: low :: high :: segmentLow :: segmentHigh :: _ =>
        some (.jumpFar (BitVec.ofNat 16 (low+256*high))
          (BitVec.ofNat 16 (segmentLow+256*segmentHigh)),5)
    | 0x06 :: _ => some (.pushSegment .es,1)
    | 0x0e :: _ => some (.pushSegment .cs,1)
    | 0x16 :: _ => some (.pushSegment .ss,1)
    | 0x1e :: _ => some (.pushSegment .ds,1)
    | 0x07 :: _ => some (.popSegment .es,1)
    | 0x17 :: _ => some (.popSegment .ss,1)
    | 0x1f :: _ => some (.popSegment .ds,1)
    | op :: tail =>
        if 0xb0 ≤ op ∧ op ≤ 0xb7 then match tail with
          | value :: _ => some (.moveByte (.reg (byteRegOfCode op))
              (.immediate (BitVec.ofNat 8 value)),2)
          | _ => none
        else if 0xb8 ≤ op ∧ op ≤ 0xbf then match tail with
          | low :: high :: _ => some (.moveWordImmediate (regOfCode op)
              (BitVec.ofNat 16 (low+256*high)),3)
          | _ => none
        else none
    | [] => none

def pushSegmentData (st : State) (source : Segment) : State :=
  let sp := st.regs .sp-BitVec.ofNat 16 2
  storeWord (setReg st .sp sp) .ss sp (st.segments source)

/-- POP reads its word using the original SS before changing a destination
segment. This data action describes uninterrupted execution; interrupt-shadow
and external interrupt conditions must be supplied by the environment model. -/
def popSegmentData (st : State) (destination : Segment) : State :=
  let value := loadWord st .ss (st.regs .sp)
  let advanced := setReg st .sp (st.regs .sp+BitVec.ofNat 16 2)
  {advanced with segments := fun segment =>
    if segment=destination then value else st.segments segment}

def execute (auxiliary : Bool) (instruction : Instruction) (length : Nat) (st : State) : State :=
  match instruction with
  | .base instruction => LogicCore.execute auxiliary instruction length st
  | .moveByte destination source => setIp
      (byteMoveData st destination (readByteSource st source)) (st.ip+BitVec.ofNat 16 length)
  | .moveWordImmediate destination value =>
      setIp (setReg st destination value) (st.ip+BitVec.ofNat 16 length)
  | .compareWordImmediate destination value => setIp
      (setFlags st (aluFlags .cmp (st.regs destination) value st.flags)) (st.ip+BitVec.ofNat 16 length)
  | .aluByte operation destination source => setIp
      (byteLocationAluData st operation destination (readByteSource st source)) (st.ip+BitVec.ofNat 16 length)
  | .jumpRelative displacement => setIp st (st.ip+BitVec.ofNat 16 length+displacement)
  | .jumpFar offset segment =>
      {st with ip := offset,segments := fun s => if s=.cs then segment else st.segments s}
  | .pushSegment source => setIp (pushSegmentData st source) (st.ip+BitVec.ofNat 16 length)
  | .popSegment destination => setIp (popSegmentData st destination) (st.ip+BitVec.ofNat 16 length)

def stepWithAuxiliary (auxiliary : Bool) (st : State) : Option State := do
  let (instruction,length) ← decode (fetch st)
  pure (execute auxiliary instruction length st)

def Step (st out : State) : Prop := ∃ auxiliary, stepWithAuxiliary auxiliary st = some out

inductive Steps : Nat → State → State → Prop where
  | zero (st) : Steps 0 st st
  | succ {n st next out} : Step st next → Steps n next out → Steps (n+1) st out

/-- Every prior operation retains the same data action and the same AF choice.
The extension does not silently choose a different undefined flag value. -/
theorem base_step_auxiliary {st out : State} {auxiliary : Bool}
    (old : LogicCore.stepWithAuxiliary auxiliary st = some out) :
    stepWithAuxiliary auxiliary st = some out := by
  cases decoded : LogicCore.decode (fetch st) with
  | none => simp [LogicCore.stepWithAuxiliary,decoded] at old
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    simpa [stepWithAuxiliary,decode,execute,LogicCore.stepWithAuxiliary,decoded] using old

theorem base_step_lift {st out : State} (old : LogicCore.Step st out) : Step st out := by
  obtain ⟨auxiliary,old⟩ := old
  exact ⟨auxiliary,base_step_auxiliary old⟩

theorem base_steps_lift {count : Nat} {st out : State}
    (old : LogicCore.Steps count st out) : Steps count st out := by
  induction old with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ (base_step_lift instruction) ih

theorem core_step_all_choices {st out : State} (old : SectorLisp.X86.step st = some out) :
    ∀ auxiliary, stepWithAuxiliary auxiliary st = some out := by
  intro auxiliary
  exact base_step_auxiliary (LogicCore.base_step_all_choices (FullCore.core_step_lift old) auxiliary)

/-- Existing GC instructions remain exact under the larger architectural
relation, including every admitted undefined-flag choice. -/
theorem core_step_exact {st expected out : State}
    (old : SectorLisp.X86.step st = some expected) (actual : Step st out) : out = expected := by
  obtain ⟨auxiliary,actual⟩ := actual
  exact Option.some.inj (actual.symm.trans (core_step_all_choices old auxiliary))

theorem core_steps_lift {count : Nat} {st out : State}
    (old : SectorLisp.X86.Steps count st out) : Steps count st out := by
  induction old with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ ⟨false,core_step_all_choices instruction false⟩ ih

theorem core_trace_exact {count : Nat} {st expected : State}
    (old : SectorLisp.X86.Steps count st expected) :
    ∀ {out}, Steps count st out → out = expected := by
  induction old with
  | zero st =>
    intro out actual
    cases actual
    rfl
  | succ instruction tail ih =>
    intro out actual
    cases actual with
    | succ actualInstruction actualTail =>
      have same := core_step_exact instruction actualInstruction
      cases same
      exact ih actualTail

theorem runtime_step_window {st : State} (loaded : RuntimeCodeLoaded st)
    (offset count : Nat) (entry : st.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (codeBound : offset+count ≤ 471)
    {instruction : Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      decode ((List.range count).map (fun i => binaryByte (offset+i)) ++ suffix) =
        some (instruction,length)) :
    ∀ auxiliary, stepWithAuxiliary auxiliary st = some (execute auxiliary instruction length st) := by
  intro auxiliary
  have consumed := fetch_runtime_prefix loaded offset count entry countBound codeBound
  have window := decoded ((fetch st).drop count)
  rw [← consumed,List.take_append_drop] at window
  unfold stepWithAuxiliary
  rw [window]
  rfl

inductive OperandSite where
  | at3 | at6 | at55 | at58 | at59 | at60 | at61 | at62 | at63 | at64 | at69 | at84 | at88 | at113 | at118 | at122 | at131 | at140 | at145 | at149 | at165 | at203 | at217 | at251 | at285 | at302 | at365 | at417 | at424
  deriving DecidableEq, Repr

def operandSiteOffset : OperandSite → Nat
  | .at3 => 3
  | .at6 => 6
  | .at55 => 55
  | .at58 => 58
  | .at59 => 59
  | .at60 => 60
  | .at61 => 61
  | .at62 => 62
  | .at63 => 63
  | .at64 => 64
  | .at69 => 69
  | .at84 => 84
  | .at88 => 88
  | .at113 => 113
  | .at118 => 118
  | .at122 => 122
  | .at131 => 131
  | .at140 => 140
  | .at145 => 145
  | .at149 => 149
  | .at165 => 165
  | .at203 => 203
  | .at217 => 217
  | .at251 => 251
  | .at285 => 285
  | .at302 => 302
  | .at365 => 365
  | .at417 => 417
  | .at424 => 424

def operandSiteLength : OperandSite → Nat
  | .at3 => 3
  | .at6 => 5
  | .at55 => 3
  | .at58 => 1
  | .at59 => 1
  | .at60 => 1
  | .at61 => 1
  | .at62 => 1
  | .at63 => 1
  | .at64 => 3
  | .at69 => 2
  | .at84 => 2
  | .at88 => 2
  | .at113 => 3
  | .at118 => 2
  | .at122 => 2
  | .at131 => 2
  | .at140 => 2
  | .at145 => 2
  | .at149 => 2
  | .at165 => 2
  | .at203 => 2
  | .at217 => 2
  | .at251 => 3
  | .at285 => 2
  | .at302 => 2
  | .at365 => 2
  | .at417 => 3
  | .at424 => 3

def operandSiteInstruction : OperandSite → Instruction
  | .at3 => .aluByte .add (.memory (eaOfCode 84 (signedByte 0) false)) (.location (.reg .dl))
  | .at6 => .jumpFar (BitVec.ofNat 16 55) (BitVec.ofNat 16 1984)
  | .at55 => .moveWordImmediate .sp (BitVec.ofNat 16 32768)
  | .at58 => .pushSegment .cs
  | .at59 => .popSegment .ds
  | .at60 => .pushSegment .cs
  | .at61 => .popSegment .es
  | .at62 => .pushSegment .cs
  | .at63 => .popSegment .ss
  | .at64 => .moveWordImmediate .bx (BitVec.ofNat 16 2)
  | .at69 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 13))
  | .at84 => .jumpRelative (signedByte 237)
  | .at88 => .moveByte (.reg .al) (.location (.reg .dl))
  | .at113 => .aluByte .cmp (.reg .dl) (.immediate (BitVec.ofNat 8 41))
  | .at118 => .moveByte (.memory (eaOfCode 61 0 false)) (.location (.reg .bh))
  | .at122 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 40))
  | .at131 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 32))
  | .at140 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 249))
  | .at145 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 46))
  | .at149 => .moveByte (.reg .ah) (.immediate (BitVec.ofNat 8 14))
  | .at165 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 13))
  | .at203 => .aluByte .cmp (.memory (eaOfCode 61 0 false)) (.location (.reg .bh))
  | .at217 => .jumpRelative (signedByte 234)
  | .at251 => .compareWordImmediate .ax (BitVec.ofNat 16 50)
  | .at285 => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 4))
  | .at302 => .jumpRelative (signedByte 191)
  | .at365 => .jumpRelative (signedByte 233)
  | .at417 => .compareWordImmediate .ax (BitVec.ofNat 16 12)
  | .at424 => .compareWordImmediate .ax (BitVec.ofNat 16 18)

/-- All added operand and transfer sites are certified against their actual
fixed-image bytes, for arbitrary unread fetch suffixes. This includes the
NIL/T boot header's memory ADD rather than interpreting it as a label. -/
theorem runtime_operand_site {st : State} (loaded : RuntimeCodeLoaded st)
    (site : OperandSite) (entry : st.ip = BitVec.ofNat 16 (operandSiteOffset site)) :
    ∀ auxiliary, stepWithAuxiliary auxiliary st =
      some (execute auxiliary (operandSiteInstruction site) (operandSiteLength site) st) := by
  apply runtime_step_window loaded (operandSiteOffset site) (operandSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  intro suffix
  cases site <;> cases suffix <;> rfl

end SectorLisp.X86.RuntimeCore

#print axioms SectorLisp.X86.RuntimeCore.base_step_auxiliary
#print axioms SectorLisp.X86.RuntimeCore.base_step_lift
#print axioms SectorLisp.X86.RuntimeCore.base_steps_lift
#print axioms SectorLisp.X86.RuntimeCore.core_step_all_choices
#print axioms SectorLisp.X86.RuntimeCore.core_step_exact
#print axioms SectorLisp.X86.RuntimeCore.core_steps_lift
#print axioms SectorLisp.X86.RuntimeCore.core_trace_exact
#print axioms SectorLisp.X86.RuntimeCore.runtime_step_window

#print axioms SectorLisp.X86.RuntimeCore.runtime_operand_site
