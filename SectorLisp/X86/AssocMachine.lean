import SectorLisp.AsmBinding
import SectorLisp.X86.HeapRep
import SectorLisp.X86.ArchitectureCore

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive AssocSite where
  | enter | head | tail | compare | branch | skip | value | ret
  deriving DecidableEq, Repr

def assocSiteOffset : AssocSite → Nat
  | .enter => 374 | .head => 376 | .tail => 378 | .compare => 380
  | .branch => 381 | .skip => 383 | .value => 385 | .ret => 387

def assocSiteLength : AssocSite → Nat
  | .compare | .ret => 1
  | _ => 2

def assocSiteInstruction : AssocSite → FullCore.Instruction
  | .enter => .core (.mov (.reg .si) (.reg .dx))
  | .head => .core (.mov (.reg .di) (.memory ⟨some .si,none,0,.ds⟩))
  | .tail => .core (.mov (.reg .si) (.memory ⟨some .bx,some .si,0,.ds⟩))
  | .compare => .scasw
  | .branch => .core (.branch .notEqual (BitVec.ofNat 16 65529))
  | .skip => .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 175)))
  | .value => .core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))
  | .ret => .core .ret

/-- The CMP at 383 consumes the AF byte at 384 as its immediate operand.
The Cdr SCASW entry is not an executed instruction on the Assoc hit path. -/
theorem assoc_site_certificate (site : AssocSite) (suffix : List Nat) :
    FullCore.decode ((List.range (assocSiteLength site)).map
      (fun i => binaryByte (assocSiteOffset site+i)) ++ suffix) =
        some (assocSiteInstruction site,assocSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem assoc_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : AssocSite)
    (entry : st.ip = BitVec.ofNat 16 (assocSiteOffset site)) :
    FullCore.step st = some (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st) := by
  apply FullCore.runtime_step_window loaded (assocSiteOffset site) (assocSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact assoc_site_certificate site

def assocEnter (st : State) := FullCore.execute (assocSiteInstruction .enter) 2 st
def assoc1 (st : State) := FullCore.execute (assocSiteInstruction .head) 2 st
def assoc2 (st : State) := FullCore.execute (assocSiteInstruction .tail) 2 (assoc1 st)
def assoc3 (st : State) := FullCore.execute (assocSiteInstruction .compare) 1 (assoc2 st)
def assoc4 (st : State) := FullCore.execute (assocSiteInstruction .branch) 2 (assoc3 st)
def assoc5 (st : State) := FullCore.execute (assocSiteInstruction .skip) 2 (assoc4 st)
def assoc6 (st : State) := FullCore.execute (assocSiteInstruction .value) 2 (assoc5 st)
def assoc7 (st : State) := FullCore.execute (assocSiteInstruction .ret) 1 (assoc6 st)

def assocFinish1 (st : State) := FullCore.execute (assocSiteInstruction .skip) 2 st
def assocFinish2 (st : State) := FullCore.execute (assocSiteInstruction .value) 2 (assocFinish1 st)
def assocFinish3 (st : State) := FullCore.execute (assocSiteInstruction .ret) 1 (assocFinish2 st)

macro "assoc_read_simp" : tactic => `(tactic| simp [assocEnter,assoc1,assoc2,assoc3,
  assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,
  effectiveOffset,setIp,setReg,setFlags,scaswData,stringDelta])

theorem assoc_reads (st : State) :
    (assoc2 st).regs .ax = st.regs .ax ∧
    (assoc2 st).regs .di = loadWord st .ds (st.regs .si) ∧
    (assoc2 st).regs .si = loadWord st .ds (st.regs .bx+st.regs .si) ∧
    (assoc2 st).memory = st.memory ∧ (assoc2 st).segments = st.segments ∧
    (assoc2 st).flags = st.flags := by
  assoc_read_simp
  rfl

private theorem lookup_machine_cell {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    (PtrInHeap next car ∧ PtrInHeap next cdr) ∧
      MachineCell st (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol => cases cell
  | cell address =>
    exact ⟨represented.children address car cdr cell,represented.encoded address car cdr cell⟩

/-- Actual DS reads obtain the binding and next environment. SCASW compares
ES against the encoded key, so ES=DS is a real procedure assumption. Bounded
encoding makes its ZF exactly pointer equality, retaining shared identities. -/
theorem assoc_compare_binding {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) {key environment binding tail other value : Ptr}
    (environmentCell : Lisp.fetch heap environment = some (binding,tail))
    (bindingCell : Lisp.fetch heap binding = some (other,value))
    (keyBound : PtrInHeap next key) (keyWord : st.regs .ax = encodePtr key)
    (environmentWord : st.regs .si = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false) :
    (assoc3 st).regs .ax = encodePtr key ∧
    (assoc3 st).regs .si = encodePtr tail ∧
    (assoc3 st).regs .di = encodePtr binding+2 ∧
    ((assoc3 st).flags.zero = true ↔ key=other) := by
  have env := lookup_machine_cell represented environmentCell
  have pair := lookup_machine_cell represented bindingCell
  have reads := assoc_reads st
  have headWord : loadWord st .ds (st.regs .si) = encodePtr binding := by
    rw [environmentWord]
    exact env.2.1
  have tailWord : loadWord st .ds (st.regs .bx+st.regs .si) = encodePtr tail := by
    rw [bx,environmentWord]
    simpa [BitVec.add_comm] using env.2.2
  have compared : loadWord (assoc2 st) .es ((assoc2 st).regs .di) = encodePtr other := by
    unfold loadWord
    rw [reads.2.2.2.2.1,reads.2.2.2.1,reads.2.1,headWord,es]
    exact pair.2.1
  refine ⟨?_,?_,?_,?_⟩
  · change (assoc2 st).regs .ax = encodePtr key
    exact reads.1.trans keyWord
  · change (assoc2 st).regs .si = encodePtr tail
    exact reads.2.2.1.trans tailWord
  · change (assoc2 st).regs .di+stringDelta (assoc2 st) 2 = encodePtr binding+2
    rw [reads.2.1,headWord]
    simp [stringDelta,reads.2.2.2.2.2,forward]
  · change (scaswData (assoc2 st)).flags.zero = true ↔ key=other
    rw [scaswData_zero,reads.1,keyWord,compared]
    constructor
    · exact encodePtr_injective represented.capacity keyBound pair.1.1
    · intro same
      exact congrArg encodePtr same

structure AssocLoopFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  registers : ∀ reg, reg ≠ .di → reg ≠ .si → after.regs reg = before.regs reg
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

/-- The whole four-instruction loop body is read-only. Neither branch writes
RAM or changes the accumulator/frontier/stack/cached BP word. -/
theorem assoc_loop_frame (st : State) : AssocLoopFrame st (assoc4 st) := by
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute]
  split <;> refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  all_goals
    intro reg apartDi apartSi
    cases reg <;> simp_all [assoc1,assoc2,assoc3,assocSiteInstruction,FullCore.execute,
      SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setFlags,setIp,
      scaswData]

private theorem assoc_loaded_frame {before after : State} (loaded : RuntimeCodeLoaded before)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [memory,segments] using loaded i bound

theorem assoc_loop_ip {st : State} (entry : st.ip = 376) :
    (assoc4 st).ip = if (assoc3 st).flags.zero then BitVec.ofNat 16 383 else BitVec.ofNat 16 376 := by
  have scanIp : (assoc3 st).ip = BitVec.ofNat 16 381 := by
    simp [assoc1,assoc2,assoc3,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,setReg,setIp,entry]
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
  rw [scanIp]
  by_cases zero : (assoc3 st).flags.zero = true
  · rw [zero]
    decide
  · have falseZero : (assoc3 st).flags.zero = false := by
      exact Bool.eq_false_of_not_eq_true zero
    rw [falseZero]
    decide

/-- Fetch and execute all four real loop instructions. Its branch state is
derived by the SCAS operation, not supplied as a successful-step premise. -/
theorem assoc_loop_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 376) :
    FullCore.Steps 4 st (assoc4 st) := by
  have firstCode : RuntimeCodeLoaded (assoc1 st) := assoc_loaded_frame loaded rfl rfl
  have secondCode : RuntimeCodeLoaded (assoc2 st) := assoc_loaded_frame loaded rfl rfl
  have thirdCode : RuntimeCodeLoaded (assoc3 st) := assoc_loaded_frame loaded rfl rfl
  have firstIp : (assoc1 st).ip = 378 := by
    simp [assoc1,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,setReg,setIp,entry]
  have secondIp : (assoc2 st).ip = 380 := by
    simp [assoc2,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,setReg,setIp,firstIp]
  have thirdIp : (assoc3 st).ip = 381 := by
    simp [assoc3,assocSiteInstruction,FullCore.execute,setIp,secondIp]
  exact .succ (assoc_site_step loaded .head entry)
    (.succ (assoc_site_step firstCode .tail firstIp)
      (.succ (assoc_site_step secondCode .compare secondIp)
        (.succ (assoc_site_step thirdCode .branch thirdIp) (.zero _))))

theorem assoc_loop_architecture_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 376) : ArchitectureCore.Steps 4 st (assoc4 st) :=
  ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (assoc_loop_steps loaded entry)))

theorem assoc_loop_architecture_exact {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 376) (actual : ArchitectureCore.Steps 4 st out) : out = assoc4 st :=
  ArchitectureCore.full_trace_exact (assoc_loop_steps loaded entry) actual

/-- The hit suffix executes the immediate CMP, reads the value at the
already-advanced DI, and returns through the actual saved stack word. No
semantic value or return IP is supplied as an opcode postcondition. -/
theorem assoc_finish_result (st : State) :
    (assocFinish3 st).regs .ax = loadWord st .ds (st.regs .di) ∧
    (assocFinish3 st).ip = loadWord st .ss (st.regs .sp) ∧
    (assocFinish3 st).regs .sp = st.regs .sp+2 ∧
    (assocFinish3 st).memory = st.memory ∧
    (assocFinish3 st).segments = st.segments ∧
    (assocFinish3 st).flags.direction = st.flags.direction ∧
    (assocFinish3 st).flags.interrupt = st.flags.interrupt ∧
    (assocFinish3 st).flags.trap = st.flags.trap ∧
    (∀ reg, reg ≠ .ax → reg ≠ .sp → (assocFinish3 st).regs reg = st.regs reg) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try { simp [assocFinish1,assocFinish2,assocFinish3,assocSiteInstruction,
    FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,
    setReg,setFlags,setIp,byteAluData,loadWord] }
  intro reg apartAx apartSp
  cases reg <;> simp_all [assocFinish1,assocFinish2,assocFinish3,assocSiteInstruction,
    FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,
    setReg,setFlags,setIp,byteAluData]

theorem assoc_finish_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 383) :
    FullCore.Steps 3 st (assocFinish3 st) := by
  have firstCode : RuntimeCodeLoaded (assocFinish1 st) := assoc_loaded_frame loaded rfl rfl
  have secondCode : RuntimeCodeLoaded (assocFinish2 st) := assoc_loaded_frame loaded rfl rfl
  have firstIp : (assocFinish1 st).ip = 385 := by
    simp [assocFinish1,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
      setIp,byteAluData,entry]
  have secondIp : (assocFinish2 st).ip = 387 := by
    simp [assocFinish2,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,setReg,setIp,firstIp]
  exact .succ (assoc_site_step loaded .skip entry)
    (.succ (assoc_site_step firstCode .value firstIp)
      (.succ (assoc_site_step secondCode .ret secondIp) (.zero _)))

theorem assoc_finish_architecture_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 383) : ArchitectureCore.Steps 3 st (assocFinish3 st) :=
  ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (assoc_finish_steps loaded entry)))

theorem assoc_finish_architecture_exact {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 383) (actual : ArchitectureCore.Steps 3 st out) : out = assocFinish3 st :=
  ArchitectureCore.full_trace_exact (assoc_finish_steps loaded entry) actual

end SectorLisp.X86

#print axioms SectorLisp.X86.assoc_site_certificate
#print axioms SectorLisp.X86.assoc_site_step
#print axioms SectorLisp.X86.assoc_reads
#print axioms SectorLisp.X86.assoc_compare_binding
#print axioms SectorLisp.X86.assoc_loop_frame
#print axioms SectorLisp.X86.assoc_loop_ip
#print axioms SectorLisp.X86.assoc_loop_steps
#print axioms SectorLisp.X86.assoc_loop_architecture_steps
#print axioms SectorLisp.X86.assoc_loop_architecture_exact
#print axioms SectorLisp.X86.assoc_finish_result
#print axioms SectorLisp.X86.assoc_finish_steps
#print axioms SectorLisp.X86.assoc_finish_architecture_steps
#print axioms SectorLisp.X86.assoc_finish_architecture_exact
