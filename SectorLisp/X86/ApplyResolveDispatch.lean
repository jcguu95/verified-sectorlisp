import SectorLisp.X86.ResolveEntryFrame
import SectorLisp.X86.ResolveDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def applyResolvePrefix (auxiliary : Bool) (st : State) := builtinHeader2 (applyDispatch auxiliary st)

/-- CMP overwrites all six arithmetic flags. Only the input control flags
are retained, so genuinely equal data/IP/control frames give equal actions. -/
theorem resolve_compare_frame_equal {before after : State}
    (frame : PairlisControlFrame before after) (ip : after.ip = before.ip) :
    builtinHeader1 after = builtinHeader1 before := by
  rcases before with ⟨regs,segments,oldIp,flags,memory⟩
  rcases after with ⟨newRegs,newSegments,newIp,newFlags,newMemory⟩
  rcases frame with ⟨sameMemory,sameSegments,sameRegs,direction,interrupt,trap⟩
  dsimp only at sameMemory sameSegments sameRegs ip direction interrupt trap
  cases sameMemory
  cases sameSegments
  cases sameRegs
  cases ip
  rcases flags with ⟨carry,parity,auxiliary,zero,sign,overflow,df,iflag,tf⟩
  rcases newFlags with ⟨newCarry,newParity,newAuxiliary,newZero,newSign,newOverflow,newDf,newIf,newTf⟩
  simp_all [builtinHeader1,builtinSiteInstruction,RuntimeCore.execute,aluFlags,setFlags,setIp]

/-- The real CMP makes the whole four-step prefix independent of the earlier
TEST auxiliary flag, while bounded AX determines the actual JNS target. -/
theorem apply_resolve_prefix_auxiliary {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol < 32768)
    (entry : st.ip = 334) (auxiliary : Bool) :
    applyResolvePrefix auxiliary st = applyResolvePrefix false st := by
  have first := apply_dispatch_frame false st
  have second := apply_dispatch_frame auxiliary st
  have frame : PairlisControlFrame (applyDispatch false st) (applyDispatch auxiliary st) :=
    ⟨second.memory.trans first.memory.symm,second.segments.trans first.segments.symm,
      second.registers.trans first.registers.symm,second.direction.trans first.direction.symm,
      second.interrupt.trans first.interrupt.symm,second.trap.trans first.trap.symm⟩
  have ip : (applyDispatch auxiliary st).ip = (applyDispatch false st).ip :=
    (apply_atom_dispatch_ip word bounded entry auxiliary).trans
      (apply_atom_dispatch_ip word bounded entry false).symm
  have compare := resolve_compare_frame_equal frame ip
  exact congrArg (fun state => RuntimeCore.execute false (builtinSiteInstruction .resolve) 2 state) compare

private theorem apply_resolve_dispatch_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

theorem apply_resolve_prefix_frame (st : State) (auxiliary : Bool) :
    PairlisControlFrame st (applyResolvePrefix auxiliary st) :=
  builtin_control_frame_trans (apply_dispatch_frame auxiliary st)
    (resolve_builtin_control_frame (applyDispatch auxiliary st))

/-- Every observed actual four-step Apply334 TEST/JNS/CMP/JA prefix reaches
the same resolve329 state. No AF choice is excluded from the observation. -/
theorem apply_resolve_prefix_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    (rep : EvalMemoryRep semantic st) (word : st.regs .ax = encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol = .resolve) (bounded : symbol < 32768)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 334) :
    ArchitectureCore.Steps 4 st (applyResolvePrefix false st) ∧
    (applyResolvePrefix false st).ip = 329 ∧
    ApplyTailFrame semantic semantic st (applyResolvePrefix false st) ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual=applyResolvePrefix false st) := by
  have dispatch := apply_dispatch_tail_frame rep loaded false
  have control := apply_dispatch_frame false st
  have ip := apply_atom_dispatch_ip word bounded entry false
  have high := (AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind
  have resolve := resolve_builtin_dispatch_execution ((congrFun control.registers .ax).trans word)
    high bounded dispatch.code ip
  refine ⟨apply_resolve_dispatch_append (apply_dispatch_steps loaded entry false) resolve.1,
    (resolve_builtin_dispatch_ips ((congrFun control.registers .ax).trans word) high bounded ip).2,
    builtin_control_apply_tail_frame rep loaded (apply_resolve_prefix_frame st false),?_⟩
  intro actual observed
  obtain ⟨middle,observedDispatch,observedResolve⟩ := pairlis_architecture_split (n := 2) (m := 2) observed
  obtain ⟨auxiliary,same⟩ := apply_dispatch_actual loaded entry observedDispatch
  cases same
  have auxiliaryDispatch := apply_dispatch_tail_frame rep loaded auxiliary
  have auxiliaryControl := apply_dispatch_frame auxiliary st
  have auxiliaryIp := apply_atom_dispatch_ip word bounded entry auxiliary
  have auxiliaryResolve := resolve_builtin_dispatch_execution ((congrFun auxiliaryControl.registers .ax).trans word)
    high bounded auxiliaryDispatch.code auxiliaryIp
  exact (auxiliaryResolve.2.2.2 actual observedResolve).trans
    (apply_resolve_prefix_auxiliary word bounded entry auxiliary)

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_compare_frame_equal
#print axioms SectorLisp.X86.apply_resolve_prefix_auxiliary
#print axioms SectorLisp.X86.apply_resolve_prefix_frame
#print axioms SectorLisp.X86.apply_resolve_prefix_execution
