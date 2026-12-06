import SectorLisp.X86.ApplyDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- Actual builtin sites include noncanonical interval dispatch and the overlapping
SCASW at384. No primitive result or high-level successful call is an opcode. -/
inductive BuiltinSite where
  | limit
  | resolve
  | first
  | atomBranch
  | printCompare
  | printBranch
  | readCompare
  | readBranch
  | carCompare
  | carBranch
  | consCompare
  | cdrBranch
  | tail
  | second
  | consBranch
  | equalTest
  | falseBranch
  | truth
  | truthReturn
  | atomTest
  | truthBranch
  | falseValue
  | falseReturn
  | cdrAdvance
  | carLoad
  | carReturn
  deriving DecidableEq, Repr

def builtinSiteOffset : BuiltinSite → Nat
  | .limit => 251
  | .resolve => 254
  | .first => 256
  | .atomBranch => 258
  | .printCompare => 260
  | .printBranch => 262
  | .readCompare => 264
  | .readBranch => 266
  | .carCompare => 268
  | .carBranch => 270
  | .consCompare => 272
  | .cdrBranch => 274
  | .tail => 276
  | .second => 278
  | .consBranch => 279
  | .equalTest => 281
  | .falseBranch => 283
  | .truth => 285
  | .truthReturn => 287
  | .atomTest => 367
  | .truthBranch => 369
  | .falseValue => 371
  | .falseReturn => 373
  | .cdrAdvance => 384
  | .carLoad => 385
  | .carReturn => 387

def builtinSiteLength : BuiltinSite → Nat
  | .limit => 3
  | .resolve => 2
  | .first => 2
  | .atomBranch => 2
  | .printCompare => 2
  | .printBranch => 2
  | .readCompare => 2
  | .readBranch => 2
  | .carCompare => 2
  | .carBranch => 2
  | .consCompare => 2
  | .cdrBranch => 2
  | .tail => 2
  | .second => 1
  | .consBranch => 2
  | .equalTest => 2
  | .falseBranch => 2
  | .truth => 2
  | .truthReturn => 1
  | .atomTest => 2
  | .truthBranch => 2
  | .falseValue => 2
  | .falseReturn => 1
  | .cdrAdvance => 1
  | .carLoad => 2
  | .carReturn => 1

def builtinSiteInstruction : BuiltinSite → RuntimeCore.Instruction
  | .limit => .compareWordImmediate .ax (BitVec.ofNat 16 50)
  | .resolve => .base (.base (.core (.branch .above (signedByte 73))))
  | .first => .base (.base (.core (.mov (.reg .di) (.memory ⟨some .si,none,0,.ds⟩))))
  | .atomBranch => .base (.base (.core (.branch .equal (signedByte 107))))
  | .printCompare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 28)))))
  | .printBranch => .base (.base (.core (.branch .equal (signedByte 151))))
  | .readCompare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 23)))))
  | .readBranch => .base (.base (.core (.branch .equal (signedByte 168))))
  | .carCompare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 34)))))
  | .carBranch => .base (.base (.core (.branch .equal (signedByte 113))))
  | .consCompare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 42)))))
  | .cdrBranch => .base (.base (.core (.branch .below (signedByte 108))))
  | .tail => .base (.base (.core (.mov (.reg .si) (.memory ⟨some .bx,some .si,0,.ds⟩))))
  | .second => .base (.base .lodsw)
  | .consBranch => .base (.base (.core (.branch .equal (signedByte 215))))
  | .equalTest => .base (.xorWord .ax .di)
  | .falseBranch => .base (.base (.core (.branch .notEqual (signedByte 86))))
  | .truth => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 4))
  | .truthReturn => .base (.base (.core (.ret)))
  | .atomTest => .base (.testWord .di .di)
  | .truthBranch => .base (.base (.core (.branch .notSign (signedByte 170))))
  | .falseValue => .base (.xorWord .ax .ax)
  | .falseReturn => .base (.base (.core (.ret)))
  | .cdrAdvance => .base (.base .scasw)
  | .carLoad => .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))
  | .carReturn => .base (.base (.core (.ret)))

/-- Ordinary kernel-checkable exact consumed-byte certificates. -/
theorem builtin_site_certificate (site : BuiltinSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (builtinSiteLength site)).map
      (fun i => binaryByte (builtinSiteOffset site+i)) ++ suffix) =
      some (builtinSiteInstruction site,builtinSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem builtin_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (builtinSiteOffset site) (builtinSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact builtin_site_certificate site

/-- The AF parameter of an observed logical step is extracted from that step,
not fixed to a convenient value. -/
theorem builtin_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st := by
  have consumed := fetch_runtime_prefix loaded (builtinSiteOffset site) (builtinSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have window := builtin_site_certificate site ((fetch st).drop (builtinSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (builtin_site_step loaded site entry auxiliary))⟩

/-- All other sites ignore AF; TEST/XOR keep their admitted choices. -/
theorem builtin_site_action_fixed (site : BuiltinSite) (auxiliary : Bool) (st : State)
    (notEqualTest : site ≠ .equalTest) (notAtomTest : site ≠ .atomTest) (notFalseValue : site ≠ .falseValue) :
    RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st =
      RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  cases site <;> first | rfl | contradiction

private theorem builtin_ip_memory_frame (st : State) (target : Word) :
    (setIp st target).memory = st.memory ∧ (setIp st target).segments = st.segments := ⟨rfl,rfl⟩

/-- These sites do not write memory or segments; this includes real RET reads
and SCASW comparisons against ES, whose status flags may change. -/
theorem builtin_site_memory_frame (site : BuiltinSite) (auxiliary : Bool) (st : State) :
    (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st).memory = st.memory ∧
    (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st).segments = st.segments := by
  cases site <;>
    simp [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,setFlags,byteAluData,byteMoveData,
      writeByteLocation,writeByteReg,lodswData,scaswData,wordXorData,wordTestData] <;>
    split <;> exact builtin_ip_memory_frame st _

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_site_certificate
#print axioms SectorLisp.X86.builtin_site_step
#print axioms SectorLisp.X86.builtin_site_cases
#print axioms SectorLisp.X86.builtin_site_action_fixed
#print axioms SectorLisp.X86.builtin_site_memory_frame
