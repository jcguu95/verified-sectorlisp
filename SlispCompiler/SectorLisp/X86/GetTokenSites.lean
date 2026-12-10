import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The actual non-BIOS instructions of GetToken. INT16 at98 remains an
architectural interrupt/environment obligation, not a successful key opcode. -/
inductive GetTokenSite where
  | enter | look | space | skip | store | exchange | zero | cache | echo
  | spaceAgain | loopSpace | paren | parenBranch | lookParen | loopLook
  | terminate | restore | returned
  deriving DecidableEq, Repr

def getTokenSiteOffset : GetTokenSite → Nat
  | .enter => 86 | .look => 88 | .space => 90 | .skip => 92
  | .store => 94 | .exchange => 95 | .zero => 96 | .cache => 100 | .echo => 102
  | .spaceAgain => 105 | .loopSpace => 107 | .paren => 109 | .parenBranch => 111
  | .lookParen => 113 | .loopLook => 116 | .terminate => 118 | .restore => 120 | .returned => 121

def getTokenSiteLength : GetTokenSite → Nat
  | .store | .exchange | .restore | .returned => 1
  | .echo | .lookParen => 3
  | _ => 2

def getTokenSiteInstruction : GetTokenSite → RuntimeCore.Instruction
  | .enter => .base (.base (.core (.mov (.reg .di) (.reg .cx))))
  | .look => .moveByte (.reg .al) (.location (.reg .dl))
  | .space | .spaceAgain => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 32)))))
  | .skip => .base (.base (.core (.branch .belowOrEqual (BitVec.ofNat 16 2))))
  | .store => .base (.base .stosb)
  | .exchange | .restore => .base (.base (.core (.xchgReg .ax .si)))
  | .zero => .base (.xorWord .ax .ax)
  | .cache => .base (.base (.core (.mov (.reg .bp) (.reg .ax))))
  | .echo => .base (.base (.core (.callRelative (BitVec.ofNat 16 44))))
  | .loopSpace => .base (.base (.core (.branch .belowOrEqual (signedByte 235))))
  | .paren => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 41)))))
  | .parenBranch => .base (.base (.core (.branch .belowOrEqual (BitVec.ofNat 16 5))))
  | .lookParen => .aluByte .cmp (.reg .dl) (.immediate (BitVec.ofNat 8 41))
  | .loopLook => .base (.base (.core (.branch .above (signedByte 226))))
  | .terminate => .moveByte (.memory ⟨some .di,none,0,.ds⟩) (.location (.reg .bh))
  | .returned => .base (.base (.core .ret))

/-- Ordinary exact consumed-byte certificates, independent of mutable
lookahead RAM, token contents or a successful BIOS service. -/
theorem get_token_site_certificate (site : GetTokenSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (getTokenSiteLength site)).map
      (fun i => binaryByte (getTokenSiteOffset site+i)) ++ suffix) =
      some (getTokenSiteInstruction site,getTokenSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem get_token_site_step {st : State} (code : RuntimeCodeLoaded st) (site : GetTokenSite)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window code (getTokenSiteOffset site) (getTokenSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact get_token_site_certificate site

/-- An observed architectural step extracts its actual AF choice. It does
not silently fix XOR's undefined auxiliary flag to one chosen trace. -/
theorem get_token_site_actual {st out : State} (code : RuntimeCodeLoaded st) (site : GetTokenSite)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) st := by
  have consumed := fetch_runtime_prefix code (getTokenSiteOffset site) (getTokenSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := get_token_site_certificate site ((fetch st).drop (getTokenSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (get_token_site_step code site entry auxiliary))⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_site_certificate
#print axioms SectorLisp.X86.get_token_site_step
#print axioms SectorLisp.X86.get_token_site_actual
