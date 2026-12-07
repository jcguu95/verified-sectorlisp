import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Fixed list-printer instructions. The recursive head/tail transfers are
actual CALLs to167, and the closing XOR is the same byte instruction used
by PutChar's CR/LF loop. No recursive print result is encoded in a site. -/
inductive PrintListSite where
  | open | saveTail | head | callHead | space | restoreTail | testTail
  | nextCons | empty | dot | callTail | close | closeXor
  deriving DecidableEq, Repr

def printListSiteOffset : PrintListSite → Nat
  | .open => 122 | .saveTail => 124 | .head => 126 | .callHead => 128
  | .space => 131 | .restoreTail => 133 | .testTail => 134 | .nextCons => 136
  | .empty => 138 | .dot => 140 | .callTail => 142 | .close => 145 | .closeXor => 147

def printListSiteLength : PrintListSite → Nat
  | .callHead | .callTail => 3
  | .restoreTail => 1
  | _ => 2

def printListSiteInstruction : PrintListSite → RuntimeCore.Instruction
  | .open => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 40))
  | .saveTail => .base (.base (.core (.push (.memory ⟨some .bx,some .si,0,.ds⟩))))
  | .head => .base (.base (.core (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩))))
  | .callHead => .base (.base (.core (.callRelative (BitVec.ofNat 16 36))))
  | .space => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 32))
  | .restoreTail => .base (.base (.core (.pop .si)))
  | .testTail => .base (.testWord .si .si)
  | .nextCons => .base (.base (.core (.branch .sign (signedByte 242))))
  | .empty => .base (.base (.core (.branch .equal (BitVec.ofNat 16 5))))
  | .dot => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 249))
  | .callTail => .base (.base (.core (.callRelative (BitVec.ofNat 16 22))))
  | .close => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 46))
  | .closeXor => .base (.xorByteImmediate .al (BitVec.ofNat 8 7))

/-- Every byte prefix is certified independently of mutable fetch lookahead. -/
theorem print_list_site_certificate (site : PrintListSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (printListSiteLength site)).map
      (fun i => binaryByte (printListSiteOffset site+i))++suffix)=
      some (printListSiteInstruction site,printListSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem print_list_site_step {before : State} (code : RuntimeCodeLoaded before)
    (site : PrintListSite) (entry : before.ip=BitVec.ofNat 16 (printListSiteOffset site))
    (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary before=
      some (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before) := by
  apply RuntimeCore.runtime_step_window code (printListSiteOffset site) (printListSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact print_list_site_certificate site

/-- The same pinned decode inverts any admitted actual list instruction,
retaining the arbitrary AF of TEST/XOR rather than choosing it to print. -/
theorem print_list_site_actual {before out : State} (code : RuntimeCodeLoaded before)
    (site : PrintListSite) (entry : before.ip=BitVec.ofNat 16 (printListSiteOffset site))
    (actual : ArchitectureCore.Step before out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before := by
  have consumed := fetch_runtime_prefix code (printListSiteOffset site) (printListSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_list_site_certificate site ((fetch before).drop (printListSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj
    (transition.symm.trans (print_list_site_step code site entry auxiliary))⟩

/-- Each site is an actual event-free CPU step. CALL target execution and
its BIOS requests must still be composed from the separate procedure proofs. -/
theorem print_list_site_execution {before : State} (code : RuntimeCodeLoaded before)
    (site : PrintListSite) (entry : before.ip=BitVec.ofNat 16 (printListSiteOffset site))
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 1 before
      (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before) ∧
    BiosExecution 1 before
      (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before)
      world world [] := by
  have cpu : RuntimeCore.Steps 1 before
      (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before) :=
    .succ ⟨auxiliary,print_list_site_step code site entry auxiliary⟩ (.zero _)
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_site_certificate
#print axioms SectorLisp.X86.print_list_site_step
#print axioms SectorLisp.X86.print_list_site_actual
#print axioms SectorLisp.X86.print_list_site_execution
