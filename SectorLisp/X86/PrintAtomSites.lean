import SectorLisp.X86.PrintCharacterBios

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The fixed string-printing loop and its initial pointer classification.
Byte offsets are the pinned binary's offsets, not source-level pseudo-steps. -/
inductive PrintAtomSite where
  | call | pointerTest | listBranch | load | byteTest | loopBranch | ret
  deriving DecidableEq, Repr

def printAtomSiteOffset : PrintAtomSite → Nat
  | .call => 167
  | .pointerTest => 170
  | .listBranch => 172
  | .load => 174
  | .byteTest => 175
  | .loopBranch => 177
  | .ret => 179

def printAtomSiteLength : PrintAtomSite → Nat
  | .call => 3
  | .load | .ret => 1
  | _ => 2

def printAtomSiteInstruction : PrintAtomSite → RuntimeCore.Instruction
  | .call => .base (.base (.core (.callRelative (BitVec.ofNat 16 0xffeb))))
  | .pointerTest => .base (.testWord .si .si)
  | .listBranch => .base (.base (.core (.branch .sign (signedByte 204))))
  | .load => .base (.base .lodsb)
  | .byteTest => .base (.testByte .al .al)
  | .loopBranch => .base (.base (.core (.branch .notEqual (signedByte 244))))
  | .ret => .base (.base (.core .ret))

/-- Every certificate consumes only its real byte prefix; symbol-name data
in the remaining fetch suffix does not have to equal any chosen image. -/
theorem print_atom_site_certificate (site : PrintAtomSite) (suffix : List Nat) :
    RuntimeCore.decode
      ((List.range (printAtomSiteLength site)).map
        (fun i => binaryByte (printAtomSiteOffset site+i)) ++ suffix)=
      some (printAtomSiteInstruction site,printAtomSiteLength site) := by
  cases site <;> cases suffix <;> rfl

/-- Every admitted logical AF choice is retained in the actual instruction. -/
theorem print_atom_site_step {machine : State} (code : RuntimeCodeLoaded machine)
    (site : PrintAtomSite) (entry : machine.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary machine=
      some (RuntimeCore.execute auxiliary (printAtomSiteInstruction site)
        (printAtomSiteLength site) machine) := by
  apply RuntimeCore.runtime_step_window code (printAtomSiteOffset site)
    (printAtomSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact print_atom_site_certificate site

/-- Invert an arbitrary actual instruction using the same fixed bytes;
no successful printer endpoint or selected semantic result is a premise. -/
theorem print_atom_site_actual {machine out : State} (code : RuntimeCodeLoaded machine)
    (site : PrintAtomSite) (entry : machine.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (actual : ArchitectureCore.Step machine out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (printAtomSiteInstruction site)
      (printAtomSiteLength site) machine := by
  have consumed := fetch_runtime_prefix code (printAtomSiteOffset site)
    (printAtomSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_atom_site_certificate site ((fetch machine).drop (printAtomSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj
    (transition.symm.trans (print_atom_site_step code site entry auxiliary))⟩

/-- Each real loop instruction has no BIOS event of its own. The CALL's
callee service is handled separately by print_character_realizes. -/
theorem print_atom_site_execution {machine : State} (code : RuntimeCodeLoaded machine)
    (site : PrintAtomSite) (entry : machine.ip=BitVec.ofNat 16 (printAtomSiteOffset site))
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 1 machine
      (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) machine) ∧
    BiosExecution 1 machine
      (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) machine)
      world world [] := by
  have cpu : RuntimeCore.Steps 1 machine
      (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) machine) :=
    .succ ⟨auxiliary,print_atom_site_step code site entry auxiliary⟩ (.zero _)
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world⟩

def printAtomLoad (machine : State) : State := FullCore.execute .lodsb 1 machine

structure PrintAtomLoadPost (before out : State) : Prop where
  entry : out.ip=175
  code : RuntimeCodeLoaded out
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  accumulator : out.regs .ax=replaceLow (before.regs .ax)
    (before.memory (physical (before.segments .ds) (before.regs .si)))
  character : readByteReg out .al=before.memory (physical (before.segments .ds) (before.regs .si))
  source : out.regs .si=before.regs .si+1
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → out.regs reg=before.regs reg
  flags : out.flags=before.flags

/-- LODSB reads the actual DS:SI byte, including the final NUL, and advances
SI. It preserves AH, DX, SP, the caller's other registers and all flags.
No name lookup or supplied desired byte replaces this memory read. -/
theorem print_atom_load_post {machine : State} (code : RuntimeCodeLoaded machine)
    (entry : machine.ip=174) (direction : machine.flags.direction=false) :
    PrintAtomLoadPost machine (printAtomLoad machine) := by
  have atIp : (printAtomLoad machine).ip=175 := by
    change machine.ip+1=175
    rw [entry]
    rfl
  have ax : (printAtomLoad machine).regs .ax=replaceLow (machine.regs .ax)
      (machine.memory (physical (machine.segments .ds) (machine.regs .si))) := by
    change (writeByteReg machine .al
      (machine.memory (physical (machine.segments .ds) (machine.regs .si)))).regs .ax= _
    exact print_replace_low _ _
  have character : readByteReg (printAtomLoad machine) .al=
      machine.memory (physical (machine.segments .ds) (machine.regs .si)) := by
    exact lodsbData_value machine
  have source : (printAtomLoad machine).regs .si=machine.regs .si+1 := by
    simp [printAtomLoad,FullCore.execute,lodsbData,setReg,setIp,stringDelta,direction]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .si →
      (printAtomLoad machine).regs reg=machine.regs reg := by
    intro reg notAx notSi
    simp [printAtomLoad,FullCore.execute,lodsbData,writeByteReg,byteRegWord,
      byteRegHigh,setReg,setIp,notAx,notSi]
  exact ⟨atIp,code,rfl,rfl,ax,character,source,registers,rfl⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_site_certificate
#print axioms SectorLisp.X86.print_atom_site_step
#print axioms SectorLisp.X86.print_atom_site_actual
#print axioms SectorLisp.X86.print_atom_site_execution
#print axioms SectorLisp.X86.print_atom_load_post
