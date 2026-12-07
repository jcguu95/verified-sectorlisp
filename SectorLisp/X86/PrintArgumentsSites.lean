import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

inductive PrintArgumentsSite where
  | exchange | testMarker | branch | cr
  deriving DecidableEq, Repr

def printArgumentsSiteOffset : PrintArgumentsSite → Nat
  | .exchange => 159 | .testMarker => 161 | .branch => 163 | .cr => 165

def printArgumentsSiteInstruction : PrintArgumentsSite → RuntimeCore.Instruction
  | .exchange => .base (.base (.core (.xchgReg .di .si)))
  | .testMarker => .base (.testWord .di .di)
  | .branch => .base (.base (.core (.branch .notEqual (BitVec.ofNat 16 5))))
  | .cr => .moveByte (.reg .al) (.immediate (BitVec.ofNat 8 13))

/-- Decoder operand order is DI/SI for87FE, although the exchange is
symmetric. All four sites have their exact two-byte pinned prefixes. -/
theorem print_arguments_site_certificate (site : PrintArgumentsSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (printArgumentsSiteOffset site+i))++suffix)=
      some (printArgumentsSiteInstruction site,2) := by
  cases site <;> cases suffix <;> rfl

theorem print_arguments_site_step {before : State} (code : RuntimeCodeLoaded before)
    (site : PrintArgumentsSite) (entry : before.ip=BitVec.ofNat 16 (printArgumentsSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary before=
      some (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before) := by
  apply RuntimeCore.runtime_step_window code (printArgumentsSiteOffset site) 2 entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact print_arguments_site_certificate site

theorem print_arguments_site_actual {before out : State} (code : RuntimeCodeLoaded before)
    (site : PrintArgumentsSite) (entry : before.ip=BitVec.ofNat 16 (printArgumentsSiteOffset site))
    (actual : ArchitectureCore.Step before out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before := by
  have consumed := fetch_runtime_prefix code (printArgumentsSiteOffset site) 2 entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_arguments_site_certificate site ((fetch before).drop 2)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (print_arguments_site_step code site entry auxiliary))⟩

theorem print_arguments_site_execution {before : State} (code : RuntimeCodeLoaded before)
    (site : PrintArgumentsSite) (entry : before.ip=BitVec.ofNat 16 (printArgumentsSiteOffset site))
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 1 before (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before) ∧
    BiosExecution 1 before (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before) world world [] := by
  have cpu : RuntimeCore.Steps 1 before (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before) :=
    .succ ⟨auxiliary,print_arguments_site_step code site entry auxiliary⟩ (.zero _)
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_site_certificate
#print axioms SectorLisp.X86.print_arguments_site_step
#print axioms SectorLisp.X86.print_arguments_site_actual
#print axioms SectorLisp.X86.print_arguments_site_execution
