import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- All real instruction boundaries of the pinned Intern procedure.
No semantic name, successful search or selected machine path is encoded here. -/
inductive InternSite where
  | save
  | lengthStart
  | subtractStart
  | includeNul
  | resetCandidate
  | reload
  | resave
  | count
  | candidate
  | compareEmpty
  | emptyBranch
  | compareName
  | matchBranch
  | decrement
  | clear
  | scan
  | scanBranch
  | nextCandidate
  | copyName
  | restore
  | returnCaller
  deriving DecidableEq, Repr

def internSiteOffset : InternSite → Nat
  | .save => 189
  | .lengthStart => 190
  | .subtractStart => 192
  | .includeNul => 194
  | .resetCandidate => 195
  | .reload => 197
  | .resave => 198
  | .count => 199
  | .candidate => 201
  | .compareEmpty => 203
  | .emptyBranch => 205
  | .compareName => 207
  | .matchBranch => 209
  | .decrement => 211
  | .clear => 212
  | .scan => 214
  | .scanBranch => 215
  | .nextCandidate => 217
  | .copyName => 219
  | .restore => 221
  | .returnCaller => 222

def internSiteLength : InternSite → Nat
  | .save => 1
  | .lengthStart => 2
  | .subtractStart => 2
  | .includeNul => 1
  | .resetCandidate => 2
  | .reload => 1
  | .resave => 1
  | .count => 2
  | .candidate => 2
  | .compareEmpty => 2
  | .emptyBranch => 2
  | .compareName => 2
  | .matchBranch => 2
  | .decrement => 1
  | .clear => 2
  | .scan => 1
  | .scanBranch => 2
  | .nextCandidate => 2
  | .copyName => 2
  | .restore => 1
  | .returnCaller => 1

def internSiteInstruction : InternSite → RuntimeCore.Instruction
  | .save => .base (.base (.core (.push (.reg .cx))))
  | .lengthStart => .base (.base (.core (.mov (.reg .bp) (.reg .di))))
  | .subtractStart => .base (.base (.core (.alu .sub (.reg .bp) (.reg .cx))))
  | .includeNul => .base (.incWord .bp)
  | .resetCandidate => .base (.xorWord .di .di)
  | .reload => .base (.base (.core (.pop .si)))
  | .resave => .base (.base (.core (.push (.reg .si))))
  | .count => .base (.base (.core (.mov (.reg .cx) (.reg .bp))))
  | .candidate => .base (.base (.core (.mov (.reg .ax) (.reg .di))))
  | .compareEmpty => .aluByte .cmp (.memory ⟨some .di,none,0,.ds⟩) (.location (.reg .bh))
  | .emptyBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 12))))
  | .compareName => .base (.base .repeCmpsb)
  | .matchBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 10))))
  | .decrement => .base (.decWord .di)
  | .clear => .base (.xorWord .ax .ax)
  | .scan => .base (.base .scasb)
  | .scanBranch => .base (.base (.core (.branch .notEqual (BitVec.ofNat 16 65533))))
  | .nextCandidate => .jumpRelative (BitVec.ofNat 16 65514)
  | .copyName => .base (.base (.core .repMovsb))
  | .restore => .base (.base (.core (.pop .cx)))
  | .returnCaller => .base (.base (.core .ret))

theorem intern_site_certificate (site : InternSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (internSiteLength site)).map
      (fun i => binaryByte (internSiteOffset site+i)) ++ suffix) =
      some (internSiteInstruction site,internSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem intern_site_step {st : State} (code : RuntimeCodeLoaded st)
    (site : InternSite) (entry : st.ip=BitVec.ofNat 16 (internSiteOffset site))
    (auxiliary : Bool) : RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (internSiteInstruction site) (internSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window code (internSiteOffset site) (internSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact intern_site_certificate site

theorem intern_site_decode {st : State} (code : RuntimeCodeLoaded st)
    (site : InternSite) (entry : st.ip=BitVec.ofNat 16 (internSiteOffset site)) :
    RuntimeCore.decode (fetch st)=some (internSiteInstruction site,internSiteLength site) := by
  have consumed := fetch_runtime_prefix code (internSiteOffset site) (internSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have recognized := intern_site_certificate site ((fetch st).drop (internSiteLength site))
  rw [← consumed,List.take_append_drop] at recognized
  exact recognized

/-- Extract the actual AF from any admitted architecture step. -/
theorem intern_site_actual {st out : State} (code : RuntimeCodeLoaded st)
    (site : InternSite) (entry : st.ip=BitVec.ofNat 16 (internSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (internSiteInstruction site) (internSiteLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict (intern_site_decode code site entry) actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (intern_site_step code site entry auxiliary))⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_site_certificate
#print axioms SectorLisp.X86.intern_site_step
#print axioms SectorLisp.X86.intern_site_decode
#print axioms SectorLisp.X86.intern_site_actual
