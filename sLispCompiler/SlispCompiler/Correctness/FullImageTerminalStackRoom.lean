import SlispCompiler.Correctness.FullImageInitialStackBoundaryEvidence
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- The top-level endpoint has no further recursive caller and may restore
   SP exactly to32768. Preserve every lower/spare/atomic bound. This contract
   supplies neither an execution history nor an advertised machine cost.
   Aided by Muse Spark and Codex. -/
structure FullImageTerminalStackRoom (semantic : AssemblyConcrete.RuntimeEvalState)
    (machine : State) (limit reserve : Nat) : Prop where
  lower : 512+reserve≤(machine.regs .sp).toNat
  upper : (machine.regs .sp).toNat≤32768
  spare : limit+1≤(machine.regs .sp).toNat-reserve
  atomic : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
    symbol+3<(machine.regs .sp).toNat-reserve

theorem RuntimeStackRoom.to_terminal {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} (room : RuntimeStackRoom semantic machine limit reserve) :
    FullImageTerminalStackRoom semantic machine limit reserve :=
  ⟨room.lower,by have := room.upper;omega,room.spare,room.atomic⟩

theorem fullCompile_initial_terminal_stack_room {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (fields : semantic.eval.atomicFields=nilAtomicFields)
    (floor : 512+reserve≤32768) (suffix : limit+1+reserve≤32768) :
    FullImageTerminalStackRoom semantic (loadBiosImage image) limit reserve := by
  have stack : ((loadBiosImage image).regs .sp).toNat=32768 := by
    rw [fullCompile_initial_stack_pointer compiled]
    rfl
  refine ⟨by rw [stack];exact floor,by rw [stack];omega,by rw [stack];omega,?_⟩
  intro symbol car cdr found
  rw [fields] at found
  by_cases nil : symbol=0
  · subst symbol
    rw [stack]
    omega
  · simp [nilAtomicFields,nil] at found

theorem FullImageTerminalStackRoom.native_entry_room {semantic : AssemblyConcrete.RuntimeEvalState}
    {image : Image} {before : State} {limit reserve : Nat}
    (room : FullImageTerminalStackRoom semantic before limit (reserve+2)) :
    RuntimeStackRoom semantic (nativeEntryAfterCall image before) limit reserve := by
  have stack := (nativeEntryAfterCall_registers (image:=image) (machine:=before)).2.2
  have child := AssemblyConcrete.stack_reserve_child_word (show 2+reserve≤reserve+2 by omega)
    room.lower stack
  refine ⟨child.2,?_,?_,?_⟩
  · rw [child.1]
    have upper := room.upper
    have lower := room.lower
    omega
  · rw [child.1]
    exact AssemblyConcrete.stack_reserve_child_frontier (show 2+reserve≤reserve+2 by omega)
      room.lower room.spare
  · intro symbol car cdr found
    rw [child.1]
    exact AssemblyConcrete.stack_reserve_child_atomic (show 2+reserve≤reserve+2 by omega)
      room.lower (room.atomic symbol car cdr found)

theorem FullImageTerminalStackRoom.return_control {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat}
    (room : RuntimeStackRoom semantic before limit reserve)
    (stack : final.regs .sp=before.regs .sp+2) :
    FullImageTerminalStackRoom semantic final limit reserve := by
  have upper := room.upper
  have sp : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [sp];have := room.lower;omega
  · rw [sp];omega
  · rw [sp];have := room.spare;omega
  · intro symbol car cdr found
    rw [sp];have := room.atomic symbol car cdr found;omega

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.RuntimeStackRoom.to_terminal
#print axioms SlispCompiler.Correctness.fullCompile_initial_terminal_stack_room
#print axioms SlispCompiler.Correctness.FullImageTerminalStackRoom.native_entry_room
#print axioms SlispCompiler.Correctness.FullImageTerminalStackRoom.return_control
