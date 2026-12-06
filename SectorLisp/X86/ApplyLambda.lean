import SectorLisp.X86.EvCadrRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem apply_lambda_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

/-- Four real instructions after Apply's cons branch: move the function to
DI, read its tail, save that tail on the actual stack, and fetch parameters. -/
inductive ApplyLambdaSite where
  | function | tail | save | parameters
  deriving DecidableEq, Repr

def applyLambdaSiteOffset : ApplyLambdaSite → Nat
  | .function => 338 | .tail => 339 | .save => 341 | .parameters => 342

def applyLambdaSiteLength : ApplyLambdaSite → Nat
  | .function | .save => 1 | _ => 2

def applyLambdaSiteInstruction : ApplyLambdaSite → FullCore.Instruction
  | .function => .core (.xchgReg .ax .di)
  | .tail => .core (.mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))
  | .save => .core (.push (.reg .di))
  | .parameters => .core (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩))

theorem apply_lambda_site_certificate (site : ApplyLambdaSite) (suffix : List Nat) :
    FullCore.decode ((List.range (applyLambdaSiteLength site)).map
      (fun i => binaryByte (applyLambdaSiteOffset site+i)) ++ suffix) =
      some (applyLambdaSiteInstruction site,applyLambdaSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem apply_lambda_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : ApplyLambdaSite)
    (entry : st.ip = BitVec.ofNat 16 (applyLambdaSiteOffset site)) :
    FullCore.step st = some (FullCore.execute (applyLambdaSiteInstruction site) (applyLambdaSiteLength site) st) := by
  apply FullCore.runtime_step_window loaded (applyLambdaSiteOffset site) (applyLambdaSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact apply_lambda_site_certificate site

def applyLambda1 (st : State) := FullCore.execute (applyLambdaSiteInstruction .function) 1 st
def applyLambda2 (st : State) := FullCore.execute (applyLambdaSiteInstruction .tail) 2 (applyLambda1 st)
def applyLambda3 (st : State) := FullCore.execute (applyLambdaSiteInstruction .save) 1 (applyLambda2 st)
def applyLambda4 (st : State) := FullCore.execute (applyLambdaSiteInstruction .parameters) 2 (applyLambda3 st)

macro "apply_lambda_simp" : tactic => `(tactic| simp [applyLambda1,applyLambda2,applyLambda3,applyLambda4,
  applyLambdaSiteInstruction,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,
  effectiveOffset,setReg,setIp,storeWord,setMemory])

theorem apply_lambda_frame (st : State) :
    (applyLambda4 st).regs .sp = st.regs .sp-2 ∧
    (applyLambda4 st).regs .dx = st.regs .dx ∧
    (applyLambda4 st).regs .si = st.regs .si ∧
    (applyLambda4 st).regs .cx = st.regs .cx ∧
    (applyLambda4 st).regs .bx = st.regs .bx ∧
    (applyLambda4 st).regs .bp = st.regs .bp ∧
    (applyLambda4 st).segments = st.segments ∧
    (applyLambda4 st).flags = st.flags ∧
    (applyLambda4 st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2))
      (loadWord st .ds (st.regs .bx+st.regs .ax)) ∧
    (applyLambda4 st).regs .di = loadWord (applyLambda4 st) .ds
      (loadWord st .ds (st.regs .bx+st.regs .ax)) := by
  apply_lambda_simp
  constructor <;> rfl

private theorem apply_lambda_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (frontier : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,frontier.trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

/-- Stack separation establishes heap/code preservation after the actual PUSH.
The saved function tail is not replaced by a semantic output assumption. -/
theorem apply_lambda_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 338)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 4 st (applyLambda4 st) ∧ ArchitectureCore.Steps 4 st (applyLambda4 st) ∧
    MachineHeap (applyLambda4 st) heap next ∧ RuntimeCodeLoaded (applyLambda4 st) ∧
    (applyLambda4 st).ip = 344 ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = applyLambda4 st) := by
  have firstHeap : MachineHeap (applyLambda1 st) heap next := apply_lambda_heap_frame rep rfl rfl rfl
  have secondHeap : MachineHeap (applyLambda2 st) heap next := apply_lambda_heap_frame firstHeap rfl rfl rfl
  have firstCode : RuntimeCodeLoaded (applyLambda1 st) := loaded
  have secondCode : RuntimeCodeLoaded (applyLambda2 st) := firstCode
  have secondSp : (applyLambda2 st).regs .sp = st.regs .sp := by apply_lambda_simp
  have layout : StackWordLayout (applyLambda2 st) ((applyLambda2 st).regs .sp-2) :=
    stack_decrement_layout (st := applyLambda2 st) cs ss 2
      (by rw [secondSp]; omega) (by rw [secondSp]; exact upper)
  have thirdHeap := pairlis_push_heap secondHeap layout (.reg .di) 1
  have thirdCode := push_runtime_loaded secondCode layout (.reg .di) 1
  have finalHeap : MachineHeap (applyLambda4 st) heap next := apply_lambda_heap_frame thirdHeap rfl rfl rfl
  have finalCode : RuntimeCodeLoaded (applyLambda4 st) := thirdCode
  have firstIp : (applyLambda1 st).ip = 339 := by apply_lambda_simp; rw [entry]; rfl
  have secondIp : (applyLambda2 st).ip = 341 := by apply_lambda_simp; rw [entry]; rfl
  have thirdIp : (applyLambda3 st).ip = 342 := by apply_lambda_simp; rw [entry]; rfl
  have finalIp : (applyLambda4 st).ip = 344 := by apply_lambda_simp; rw [entry]; rfl
  have trace : FullCore.Steps 4 st (applyLambda4 st) :=
    .succ (apply_lambda_site_step loaded .function entry)
      (.succ (apply_lambda_site_step firstCode .tail firstIp)
        (.succ (apply_lambda_site_step secondCode .save secondIp)
          (.succ (apply_lambda_site_step thirdCode .parameters thirdIp) (.zero _))))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,finalIp,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- Every byte outside the exact two-byte saved-tail slot is preserved. -/
theorem apply_lambda_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (applyLambda4 st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,apply_lambda_word_two,offset]
  rw [(apply_lambda_frame st).2.2.2.2.2.2.2.2.1]
  exact write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

theorem apply_lambda_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 338)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-6) : EvalMemoryRep semantic (applyLambda4 st) := by
  have execution := apply_lambda_execution rep.heap loaded entry cs ss lower upper
  have frame := apply_lambda_frame st
  refine ⟨execution.2.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds)
  · intro symbol car cdr defined distance bound
    have symbolBound := (rep.atomic symbol car cdr defined).1
    have below := atomicBelow symbol car cdr defined
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply apply_lambda_byte_frame ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr defined
    exact (rep.atomic symbol car cdr defined).2.1

/-- POP in EvCadr later reads this actual saved function-tail word. -/
theorem apply_lambda_saved_tail (st : State) :
    loadWord (applyLambda4 st) .ss ((applyLambda4 st).regs .sp) =
      loadWord st .ds (st.regs .bx+st.regs .ax) := by
  unfold loadWord
  rw [(apply_lambda_frame st).1,(apply_lambda_frame st).2.2.2.2.2.2.1,
    (apply_lambda_frame st).2.2.2.2.2.2.2.2.1,write16_at]
  rfl

structure ApplyLambdaPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (functionTail parametersPtr : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 344
  parameters : out.regs .di = encodePtr parametersPtr
  parametersBound : PtrInHeap semantic.data.next parametersPtr
  savedTail : loadWord out .ss (out.regs .sp) = encodePtr functionTail
  stack : out.regs .sp = before.regs .sp-2
  arguments : out.regs .si = before.regs .si
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- Function CDR and parameters CAR are derived from source/current represented
memory; both stack and Pairlis input pointers arise from real instructions. -/
theorem apply_lambda_typed_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {function tag functionTail parameters bodyTail : Ptr} (rep : EvalMemoryRep semantic st)
    (functionCell : AssemblyLisp.fetch semantic function = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic functionTail = some (parameters,bodyTail))
    (functionWord : st.regs .ax = encodePtr function) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 338)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-6) :
    ArchitectureCore.Steps 4 st (applyLambda4 st) ∧
    ApplyLambdaPost semantic st (applyLambda4 st) functionTail parameters ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual →
      ApplyLambdaPost semantic st actual functionTail parameters) := by
  have execution := apply_lambda_execution rep.heap loaded entry cs ss lower upper
  have finalRep := apply_lambda_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have functionWords := assembly_fetch_words rep functionCell
  have tailWord : loadWord st .ds (st.regs .bx+st.regs .ax) = encodePtr functionTail := by
    rw [bx,functionWord,BitVec.add_comm]
    exact functionWords.2.2
  have parameterWords := assembly_fetch_words finalRep tailCell
  have parameterWord : (applyLambda4 st).regs .di = encodePtr parameters := by
    rw [(apply_lambda_frame st).2.2.2.2.2.2.2.2.2,tailWord]
    exact parameterWords.2.1
  have frame := apply_lambda_frame st
  have post : ApplyLambdaPost semantic st (applyLambda4 st) functionTail parameters :=
    ⟨finalRep,execution.2.2.2.1,execution.2.2.2.2.1,parameterWord,parameterWords.1.1,
      (apply_lambda_saved_tail st).trans tailWord,frame.1,frame.2.2.1,frame.2.1,
      frame.2.2.2.2.1,frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2.1⟩
  refine ⟨execution.2.1,post,?_⟩
  intro actual observed
  rw [execution.2.2.2.2.2 actual observed]
  exact post

/-- The input name table and each NUL byte survive the saved-tail store. -/
theorem apply_lambda_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (lower : 518 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-6) :
    SymbolTableRep (applyLambda4 st) names symbolEnd := by
  intro offset name found
  have represented := table offset name found
  refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
  intro i inside
  have nameBound := represented.2.bound
  have tableBound := represented.1
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat =
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [(apply_lambda_frame st).2.2.2.2.2.2.1]
  apply apply_lambda_byte_frame ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_lambda_site_certificate
#print axioms SectorLisp.X86.apply_lambda_site_step
#print axioms SectorLisp.X86.apply_lambda_frame
#print axioms SectorLisp.X86.apply_lambda_execution
#print axioms SectorLisp.X86.apply_lambda_byte_frame
#print axioms SectorLisp.X86.apply_lambda_eval_memory
#print axioms SectorLisp.X86.apply_lambda_saved_tail
#print axioms SectorLisp.X86.apply_lambda_typed_execution
#print axioms SectorLisp.X86.apply_lambda_symbols
