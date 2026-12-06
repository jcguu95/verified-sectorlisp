import SectorLisp.X86.StringData
import SectorLisp.X86.RuntimeCode

namespace SectorLisp.X86.FullCore

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Conservative extension of the already checked GC instruction model.
The remaining logic, immediate, branch and BIOS rules are still required;
the module name does not assert complete instruction coverage. -/
inductive Instruction where
  | core : SectorLisp.X86.Instruction → Instruction
  | lodsb | lodsw | stosb | scasb | scasw | repeCmpsb
  deriving DecidableEq, Repr

def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match SectorLisp.X86.decode bytes with
  | some (instruction,length) => some (.core instruction,length)
  | none => match bytes with
    | 0xac :: _ => some (.lodsb,1)
    | 0xad :: _ => some (.lodsw,1)
    | 0xaa :: _ => some (.stosb,1)
    | 0xae :: _ => some (.scasb,1)
    | 0xaf :: _ => some (.scasw,1)
    | 0xf3 :: 0xa6 :: _ => some (.repeCmpsb,2)
    | _ => none

def execute (instruction : Instruction) (length : Nat) (st : State) : State :=
  match instruction with
  | .core instruction => SectorLisp.X86.execute instruction length st
  | .lodsb => setIp (lodsbData st) (st.ip+BitVec.ofNat 16 length)
  | .lodsw => setIp (lodswData st) (st.ip+BitVec.ofNat 16 length)
  | .stosb => setIp (stosbData st) (st.ip+BitVec.ofNat 16 length)
  | .scasb => setIp (scasbData st) (st.ip+BitVec.ofNat 16 length)
  | .scasw => setIp (scaswData st) (st.ip+BitVec.ofNat 16 length)
  | .repeCmpsb => setIp (repeCmpsbData st) (st.ip+BitVec.ofNat 16 length)

def step (st : State) : Option State := do
  let (instruction,length) ← decode (fetch st)
  pure (execute instruction length st)

inductive Steps : Nat → State → State → Prop where
  | zero (st) : Steps 0 st st
  | succ {n st next out} : step st = some next → Steps n next out → Steps (n+1) st out

/-- A successful old instruction retains its decoder choice and exact state
action. Extending the model therefore cannot change any established GC step. -/
theorem core_step_lift {st out : State} (old : SectorLisp.X86.step st = some out) :
    step st = some out := by
  cases decoded : SectorLisp.X86.decode (fetch st) with
  | none => simp [SectorLisp.X86.step,decoded] at old
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    simpa [step,decode,execute,SectorLisp.X86.step,decoded] using old

/-- The entire actual GC instruction trace lifts with the same number of
instructions and exact initial/final states, rather than being assumed as one
new GC opcode or replaced by a summary transition. -/
theorem core_steps_lift {count : Nat} {st out : State}
    (old : SectorLisp.X86.Steps count st out) : Steps count st out := by
  induction old with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ (core_step_lift instruction) ih

theorem decode_lodsb (suffix : List Nat) : decode (0xac :: suffix) = some (.lodsb,1) := by
  cases suffix <;> rfl

theorem decode_lodsw (suffix : List Nat) : decode (0xad :: suffix) = some (.lodsw,1) := by
  cases suffix <;> rfl

theorem decode_stosb (suffix : List Nat) : decode (0xaa :: suffix) = some (.stosb,1) := by
  cases suffix <;> rfl

theorem decode_scasb (suffix : List Nat) : decode (0xae :: suffix) = some (.scasb,1) := by
  cases suffix <;> rfl

theorem decode_scasw (suffix : List Nat) : decode (0xaf :: suffix) = some (.scasw,1) := by
  cases suffix <;> rfl

theorem decode_repeCmpsb (suffix : List Nat) :
    decode (0xf3 :: 0xa6 :: suffix) = some (.repeCmpsb,2) := by rfl

/-- The extension consumes only the certified fixed-byte prefix. Mutable
symbol bytes in the mathematical fetch suffix impose no extra assumptions. -/
theorem runtime_step_window {st : State} (loaded : RuntimeCodeLoaded st)
    (offset count : Nat) (entry : st.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (codeBound : offset+count ≤ 471)
    {instruction : Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      decode ((List.range count).map (fun i => binaryByte (offset+i)) ++ suffix) =
        some (instruction,length)) :
    step st = some (execute instruction length st) := by
  have consumed := fetch_runtime_prefix loaded offset count entry countBound codeBound
  have window := decoded ((fetch st).drop count)
  rw [← consumed,List.take_append_drop] at window
  unfold step
  rw [window]
  rfl

inductive StringSite where
  | tokenStore | atomLoad | internCompare | internScan | builtinCadr
  | parameterCar | assocCompare | cdrSkip | clauseTest | evalHead
  deriving DecidableEq, Repr

def stringSiteOffset : StringSite → Nat
  | .tokenStore => 94
  | .atomLoad => 174
  | .internCompare => 207
  | .internScan => 214
  | .builtinCadr => 278
  | .parameterCar => 348
  | .assocCompare => 380
  | .cdrSkip => 384
  | .clauseTest => 393
  | .evalHead => 416

def stringSiteLength : StringSite → Nat
  | .internCompare => 2
  | _ => 1

def stringSiteInstruction : StringSite → Instruction
  | .tokenStore => .stosb
  | .atomLoad => .lodsb
  | .internCompare => .repeCmpsb
  | .internScan => .scasb
  | .builtinCadr | .parameterCar | .clauseTest | .evalHead => .lodsw
  | .assocCompare | .cdrSkip => .scasw

/-- All ten string-instruction sites are tied to their actual consumed bytes
in the pinned image, for arbitrary mutable fetch suffixes. The step result is
proved from memory representation and decoding, not supplied as a premise. -/
theorem runtime_string_site {st : State} (loaded : RuntimeCodeLoaded st)
    (site : StringSite) (entry : st.ip = BitVec.ofNat 16 (stringSiteOffset site)) :
    step st = some (execute (stringSiteInstruction site) (stringSiteLength site) st) := by
  apply runtime_step_window loaded (stringSiteOffset site) (stringSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  intro suffix
  cases site <;> cases suffix <;> rfl

end SectorLisp.X86.FullCore

#print axioms SectorLisp.X86.FullCore.core_step_lift
#print axioms SectorLisp.X86.FullCore.core_steps_lift
#print axioms SectorLisp.X86.FullCore.decode_lodsb
#print axioms SectorLisp.X86.FullCore.decode_lodsw
#print axioms SectorLisp.X86.FullCore.decode_stosb
#print axioms SectorLisp.X86.FullCore.decode_scasb
#print axioms SectorLisp.X86.FullCore.decode_scasw
#print axioms SectorLisp.X86.FullCore.decode_repeCmpsb
#print axioms SectorLisp.X86.FullCore.runtime_step_window
#print axioms SectorLisp.X86.FullCore.runtime_string_site
