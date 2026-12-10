import SectorLisp.X86.GetListTokenPrelude

namespace SectorLisp.X86
set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Complete resources derived by GetList's real CALL, indexed by its original
caller and actual called state. This packages proven facts rather than a
successful token run or an assumed GetToken input invariant. -/
structure GetListTokenEntryPost (semantic : AssemblyLisp.EvalState) (before called : State)
    (records : List (Nat × List Byte)) (finish : Nat) (world : BiosWorld) : Prop where
  steps : ArchitectureCore.Steps 1 before called
  bios : BiosExecution 1 before called world world []
  representation : EvalMemoryRep semantic called
  symbols : SymbolScanRep called 0 records finish
  code : RuntimeCodeLoaded called
  entry : called.ip=86
  stackNat : (called.regs .sp).toNat=(before.regs .sp).toNat-2
  forward : called.flags.direction=false
  cs : called.segments .cs=0x7c0
  es : called.segments .es=0x7c0
  ss : called.segments .ss=0x7c0
  lower : 520≤(called.regs .sp).toNat
  upper : (called.regs .sp).toNat+1<32768
  fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(called.regs .sp).toNat-8
  tableSeparate : finish<(called.regs .sp).toNat-8
  zero : readByteReg called .bh=0
  pending : readByteReg called .dl=readByteReg before .dl
  caller : loadWord called .ss (called.regs .sp)=291

/-- Initial GetList resources imply every actual GetToken-call input. SP522
and the ten-byte field/table floor account for GetList's CALL plus GetToken's
later CALL/INT. No post-CALL memory or register condition is an input. -/
theorem get_list_token_entry_resources {semantic : AssemblyLisp.EvalState} {before : State}
    {finish : Nat} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (world : BiosWorld) :
    GetListTokenEntryPost semantic before (getListTokenCall before) records finish world := by
  have called := get_list_token_prelude_execution rep.heap code entry cs ss (by omega) upper world
  have callRep := get_list_token_call_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have below := fields symbol car cdr defined; omega)
  have callScan := get_list_token_call_symbols scan entry rep.heap.ds ss (by omega) upper (by omega)
  have regs := get_list_token_call_registers before
  have stackNat : ((getListTokenCall before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [regs.1]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  refine ⟨called.1,called.2.1,callRep,callScan,called.2.2.2.1,called.2.2.2.2.1,stackNat,
    (congrArg (fun flags => flags.direction) regs.2.2.2).trans forward,
    (congrFun regs.2.2.1 .cs).trans cs,(congrFun regs.2.2.1 .es).trans es,(congrFun regs.2.2.1 .ss).trans ss,
    by rw [stackNat]; omega,by rw [stackNat]; omega,?_,by rw [stackNat]; omega,?_,?_,
    get_list_token_call_return_word entry⟩
  · intro symbol car cdr defined
    rw [stackNat]
    have below := fields symbol car cdr defined
    omega
  · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [regs.2.1 .bx (by decide)]
    exact zero
  · simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [regs.2.1 .dx (by decide)]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_token_entry_resources
