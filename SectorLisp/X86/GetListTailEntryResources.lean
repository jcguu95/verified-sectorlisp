import SectorLisp.X86.GetListTailFrames

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Complete recursive GetList inputs derived by PUSH298/CALL299.
The saved head pointer is separate from the actual return word302; initial
fourteen-byte field/table separation accounts for both new saves and the
callee's later token CALL/INT footprint. No recursive result is assumed. -/
structure GetListTailEntryPost (semantic : AssemblyLisp.EvalState) (before called : State)
    (headValue : Ptr) (records : List (Nat × List Byte)) (finish : Nat) (world : BiosWorld) : Prop where
  steps : ArchitectureCore.Steps 2 before called
  bios : BiosExecution 2 before called world world []
  representation : EvalMemoryRep semantic called
  symbols : SymbolScanRep called 0 records finish
  code : RuntimeCodeLoaded called
  entry : called.ip=288
  savedHead : loadWord called .ss (before.regs .sp-2)=encodePtr headValue
  headBound : PtrInHeap semantic.data.next headValue
  caller : loadWord called .ss (called.regs .sp)=302
  stack : called.regs .sp=before.regs .sp-2-2
  stackNat : (called.regs .sp).toNat=(before.regs .sp).toNat-4
  forward : called.flags.direction=false
  cs : called.segments .cs=0x7c0
  es : called.segments .es=0x7c0
  ss : called.segments .ss=0x7c0
  lower : 522≤(called.regs .sp).toNat
  upper : (called.regs .sp).toNat+1<32768
  fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(called.regs .sp).toNat-10
  tableSeparate : finish<(called.regs .sp).toNat-10
  zero : readByteReg called .bh=0
  pending : readByteReg called .dl=readByteReg before .dl
  registers : ∀ reg, reg≠.sp → called.regs reg=before.regs reg
  segments : called.segments=before.segments
  flags : called.flags=before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord called .ss offset=loadWord before .ss offset

/-- Recursive token-scan resources are derived entirely from the current
head-return state and actual saves. The caller supplies only initial RAM,
heap bounds and the independently computed head pointer. -/
theorem get_list_tail_entry_resources {semantic : AssemblyLisp.EvalState} {before : State}
    {headValue : Ptr} {records : List (Nat × List Byte)} {finish : Nat}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=298)
    (headWord : before.regs .ax=encodePtr headValue) (headBound : PtrInHeap semantic.data.next headValue)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 526≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-14)
    (tableSeparate : finish<(before.regs .sp).toNat-14) (zero : readByteReg before .bh=0)
    (world : BiosWorld) :
    GetListTailEntryPost semantic before (getListTailCall before) headValue records finish world := by
  have actual := get_list_tail_prep_execution rep.heap code entry cs ss (by omega) upper world
  have memory := get_list_tail_prep_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have below := fields symbol car cdr defined; omega) world
  have symbols := get_list_tail_prep_symbols scan entry rep.heap.ds ss (by omega) upper (by omega)
  have regs := get_list_tail_prep_registers before
  have stackNat := get_list_tail_prep_stack_nat (st := before) (by omega)
  have zeroAfter : readByteReg (getListTailCall before) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [regs.2.1 .bx (by decide)]
    exact zero
  have pendingAfter : readByteReg (getListTailCall before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [regs.2.1 .dx (by decide)]
  refine ⟨actual.1,actual.2.1,memory,symbols,actual.2.2.2.1,actual.2.2.2.2.1,
    (get_list_tail_prep_saved_head entry ss (by omega) upper).trans headWord,headBound,get_list_tail_prep_return entry,
    regs.1,stackNat,(congrArg (fun flags => flags.direction) regs.2.2.2).trans forward,
    (congrFun regs.2.2.1 .cs).trans cs,(congrFun regs.2.2.1 .es).trans es,(congrFun regs.2.2.1 .ss).trans ss,
    by rw [stackNat]; omega,by rw [stackNat]; omega,?_,by rw [stackNat]; omega,zeroAfter,pendingAfter,
    regs.2.1,regs.2.2.1,regs.2.2.2,
    fun offset above bounded => get_list_tail_prep_caller_word entry ss (by omega) upper above bounded⟩
  intro symbol car cdr defined
  rw [stackNat]
  have below := fields symbol car cdr defined
  omega

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_tail_entry_resources
