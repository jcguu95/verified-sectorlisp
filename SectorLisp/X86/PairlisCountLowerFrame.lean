import SectorLisp.X86.PairlisLowerFrames
import SectorLisp.X86.PairlisRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Every actual execution of the finite semantic Pairlis count protects the
same lower interval. Each binding iteration restores SP, so the floor is
constant SP-4 rather than a bound that grows with the number of bindings.
All admitted TEST AF choices are included. No actual child endpoint is given. -/
theorem pairlis_count_lower_frame {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds limit : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data=data) {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di=encodePtr parameters) (argumentWord : machine.regs .si=encodePtr arguments)
    (environmentWord : machine.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction=false) (loaded : RuntimeCodeLoaded machine) (entry : machine.ip=344)
    (space : data.next+2*rounds<8192) (bx : machine.regs .bx=2)
    (cs : machine.segments .cs=0x7c0) (ss : machine.segments .ss=0x7c0)
    (lower : 516≤(machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(machine.regs .sp).toNat-4)
    (bounded : limit<32768) (floor : limit<(machine.regs .sp).toNat-4)
    {out : State} (observed : ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out) :
    RuntimeLowerFrame machine out limit := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
    obtain ⟨auxiliary,equal⟩ := pairlis_dispatch_actual loaded entry observed
    subst out
    have frame := pairlis_dispatch_frame auxiliary machine
    exact runtime_lower_frame_readonly frame.memory frame.segments
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
    have inputParameters : Lisp.fetch semantic.data.heap parameters=some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments=some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2<8192 := by rw [same]; omega
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data=Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1<data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds<8192 := by
      change data.next+2+2*rounds<8192
      omega
    have normalized : ArchitectureCore.Steps (25+AssemblyLisp.pairlisInstructionCount rounds) machine out := by
      simpa only [AssemblyLisp.pairlis_instruction_count_succ] using observed
    obtain ⟨middle,observedIteration,observedSuffix⟩ := pairlis_architecture_split
      (n := 25) (m := AssemblyLisp.pairlisInstructionCount rounds) normalized
    obtain ⟨auxiliary,equal,post⟩ := pairlis_iteration_actual_refines rep inputParameters inputArguments
      parameterWord argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss
      lower upper atomicBelow observedIteration
    have actualPrefix : RuntimeLowerFrame machine middle limit := by
      rw [equal]
      exact pairlis_iteration_lower_frame rep inputParameters inputArguments parameterWord argumentWord
        forward loaded entry currentRoom bx cs ss lower upper atomicBelow bounded floor auxiliary
    have nextEnvironmentWord : middle.regs .dx=encodePtr (.cell (data.next+1)) := by
      simpa only [same] using post.newEnvironment
    have nextLower : 516≤(middle.regs .sp).toNat := by rw [post.stack]; exact lower
    have nextUpper : (middle.regs .sp).toNat+1<32768 := by rw [post.stack]; exact upper
    have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol=some (car,cdr) →
        symbol+3<(middle.regs .sp).toNat-4 := by
      intro symbol car cdr defined
      rw [post.stack]
      exact atomicBelow symbol car cdr defined
    have nextFloor : limit<(middle.regs .sp).toNat-4 := by rw [post.stack]; exact floor
    have suffix := ih (semantic := nextSemantic) (same := nextSame) (machine := middle)
      post.representation post.parameters post.arguments nextEnvironmentWord nextBound
      (post.direction.trans forward) post.code post.entry nextSpace (post.bx.trans bx)
      ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
      nextLower nextUpper nextAtomic bounded nextFloor observedSuffix
    exact runtime_lower_frame_trans actualPrefix suffix

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_lower_frame
