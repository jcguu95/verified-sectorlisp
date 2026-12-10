import SectorLisp.X86.FullCore
import SectorLisp.X86.LogicData

namespace SectorLisp.X86.LogicCore

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The fixed binary's register logical operations and word INC/DEC extend
the string/GC model. Immediate moves, byte memory forms and BIOS remain to be
added before this is the complete runtime instruction model. -/
inductive Instruction where
  | base : FullCore.Instruction → Instruction
  | testWord (left right : Reg)
  | testByte (left right : ByteReg)
  | xorWord (destination source : Reg)
  | xorByteImmediate (destination : ByteReg) (source : Byte)
  | incWord (destination : Reg)
  | decWord (destination : Reg)
  deriving DecidableEq, Repr

def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match FullCore.decode bytes with
  | some (instruction,length) => some (.base instruction,length)
  | none => match bytes with
    | 0x85 :: m :: _ => if m < 256 ∧ m/64=3 then
        some (.testWord (regOfCode m) (regOfCode (m/8)),2) else none
    | 0x84 :: m :: _ => if m < 256 ∧ m/64=3 then
        some (.testByte (byteRegOfCode m) (byteRegOfCode (m/8)),2) else none
    | 0x31 :: m :: _ => if m < 256 ∧ m/64=3 then
        some (.xorWord (regOfCode m) (regOfCode (m/8)),2) else none
    | 0x34 :: value :: _ => some (.xorByteImmediate .al (BitVec.ofNat 8 value),2)
    | op :: _ =>
        if 0x40 ≤ op ∧ op ≤ 0x47 then some (.incWord (regOfCode op),1) else
        if 0x48 ≤ op ∧ op ≤ 0x4f then some (.decWord (regOfCode op),1) else none
    | [] => none

/-- AF is a parameter of each logical action. Every defined result and flag
comes from the operation; no chosen AF value is part of the architectural
specification. The base/INC/DEC instructions ignore this parameter. -/
def execute (auxiliary : Bool) (instruction : Instruction) (length : Nat) (st : State) : State :=
  match instruction with
  | .base instruction => FullCore.execute instruction length st
  | .testWord left right => setIp
      (wordTestData st (st.regs left) (st.regs right) auxiliary) (st.ip+BitVec.ofNat 16 length)
  | .testByte left right => setIp
      (byteTestData st (readByteReg st left) (readByteReg st right) auxiliary) (st.ip+BitVec.ofNat 16 length)
  | .xorWord destination source => setIp
      (wordXorData st destination (st.regs source) auxiliary) (st.ip+BitVec.ofNat 16 length)
  | .xorByteImmediate destination source => setIp
      (byteXorData st destination source auxiliary) (st.ip+BitVec.ofNat 16 length)
  | .incWord destination => setIp (incWordData st destination) (st.ip+BitVec.ofNat 16 length)
  | .decWord destination => setIp (decWordData st destination) (st.ip+BitVec.ofNat 16 length)

def stepWithAuxiliary (auxiliary : Bool) (st : State) : Option State := do
  let (instruction,length) ← decode (fetch st)
  pure (execute auxiliary instruction length st)

/-- A machine transition permits either AF value independently at each step.
Tests of the defined flags and all input/output data are still exact. -/
def Step (st out : State) : Prop := ∃ auxiliary, stepWithAuxiliary auxiliary st = some out

inductive Steps : Nat → State → State → Prop where
  | zero (st) : Steps 0 st st
  | succ {n st next out} : Step st next → Steps n next out → Steps (n+1) st out

theorem base_step_all_choices {st out : State} (old : FullCore.step st = some out) :
    ∀ auxiliary, stepWithAuxiliary auxiliary st = some out := by
  intro auxiliary
  cases decoded : FullCore.decode (fetch st) with
  | none => simp [FullCore.step,decoded] at old
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    simpa [stepWithAuxiliary,decode,execute,FullCore.step,decoded] using old

/-- The previously proved GC/string steps have no new nondeterministic data
effects. Every allowed AF choice gives the same exact old output state. -/
theorem base_step_exact {st expected out : State}
    (old : FullCore.step st = some expected) (actual : Step st out) : out = expected := by
  obtain ⟨auxiliary,actual⟩ := actual
  exact Option.some.inj (actual.symm.trans (base_step_all_choices old auxiliary))

theorem base_steps_lift {count : Nat} {st out : State}
    (old : FullCore.Steps count st out) : Steps count st out := by
  induction old with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ ⟨false,base_step_all_choices instruction false⟩ ih

/-- Every trace of the same length implementing an established base trace
has its exact output, for all permitted AF choices. This is stronger than
exhibiting one convenient value for an undefined hardware flag. -/
theorem base_trace_exact {count : Nat} {st expected : State}
    (old : FullCore.Steps count st expected) :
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
      have same := base_step_exact instruction actualInstruction
      cases same
      exact ih actualTail

/-- Consumed bytes, rather than successful machine postconditions, establish
each logical step. The result is proved for every allowed AF value. -/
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

inductive LogicSite where
  | at0 | at1 | at2 | at96 | at134 | at147 | at161 | at170 | at175 | at194 | at195 | at211 | at212 | at223 | at281 | at334 | at344 | at367 | at371 | at398 | at409
  deriving DecidableEq, Repr

def logicSiteOffset : LogicSite → Nat
  | .at0 => 0
  | .at1 => 1
  | .at2 => 2
  | .at96 => 96
  | .at134 => 134
  | .at147 => 147
  | .at161 => 161
  | .at170 => 170
  | .at175 => 175
  | .at194 => 194
  | .at195 => 195
  | .at211 => 211
  | .at212 => 212
  | .at223 => 223
  | .at281 => 281
  | .at334 => 334
  | .at344 => 344
  | .at367 => 367
  | .at371 => 371
  | .at398 => 398
  | .at409 => 409

def logicSiteLength : LogicSite → Nat
  | .at0 => 1
  | .at1 => 1
  | .at2 => 1
  | .at96 => 2
  | .at134 => 2
  | .at147 => 2
  | .at161 => 2
  | .at170 => 2
  | .at175 => 2
  | .at194 => 1
  | .at195 => 2
  | .at211 => 1
  | .at212 => 2
  | .at223 => 2
  | .at281 => 2
  | .at334 => 2
  | .at344 => 2
  | .at367 => 2
  | .at371 => 2
  | .at398 => 2
  | .at409 => 2

def logicSiteInstruction : LogicSite → Instruction
  | .at0 => .decWord .si
  | .at1 => .decWord .cx
  | .at2 => .decWord .sp
  | .at96 => .xorWord .ax .ax
  | .at134 => .testWord .si .si
  | .at147 => .xorByteImmediate .al (BitVec.ofNat 8 7)
  | .at161 => .testWord .di .di
  | .at170 => .testWord .si .si
  | .at175 => .testByte .al .al
  | .at194 => .incWord .bp
  | .at195 => .xorWord .di .di
  | .at211 => .decWord .di
  | .at212 => .xorWord .ax .ax
  | .at223 => .testWord .di .di
  | .at281 => .xorWord .ax .di
  | .at334 => .testWord .ax .ax
  | .at344 => .testWord .di .di
  | .at367 => .testWord .di .di
  | .at371 => .xorWord .ax .ax
  | .at398 => .testWord .ax .ax
  | .at409 => .testWord .ax .ax

/-- Each TEST/XOR/INC/DEC site is decoded from the exact pinned binary prefix.
The source-generated cases remain ordinary Lean proof obligations, checked by
the kernel; Python generation is not itself verification. -/
theorem runtime_logic_site {st : State} (loaded : RuntimeCodeLoaded st)
    (site : LogicSite) (entry : st.ip = BitVec.ofNat 16 (logicSiteOffset site)) :
    ∀ auxiliary, stepWithAuxiliary auxiliary st =
      some (execute auxiliary (logicSiteInstruction site) (logicSiteLength site) st) := by
  apply runtime_step_window loaded (logicSiteOffset site) (logicSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  intro suffix
  cases site <;> cases suffix <;> rfl

end SectorLisp.X86.LogicCore

#print axioms SectorLisp.X86.LogicCore.base_step_all_choices
#print axioms SectorLisp.X86.LogicCore.base_step_exact
#print axioms SectorLisp.X86.LogicCore.base_steps_lift
#print axioms SectorLisp.X86.LogicCore.base_trace_exact
#print axioms SectorLisp.X86.LogicCore.runtime_step_window

#print axioms SectorLisp.X86.LogicCore.runtime_logic_site
