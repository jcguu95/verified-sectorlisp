import SectorLisp.X86.PutCharCompletePrefix
import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Actual100 MOVBP/102 CALL is a guarded prefix with the real saved105.
Machine heap/code preservation comes from the true CALL write interval. -/
theorem get_token_echo_call_prefix {before : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 2 before (getTokenEchoCall before) world world [] ∧
      MachineHeap (getTokenEchoCall before) heap next ∧ RuntimeCodeLoaded (getTokenEchoCall before) ∧
      (getTokenEchoCall before).ip=149 ∧ loadWord (getTokenEchoCall before) .ss ((getTokenEchoCall before).regs .sp)=105 := by
  have cacheCode : RuntimeCodeLoaded (getTokenCache before) := code
  have cacheIp : (getTokenCache before).ip=102 := by change before.ip+2=102; rw [entry]; rfl
  have first := get_token_cpu_prefix code .cache entry (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (getTokenCache before) world world [] at first
  have second := get_token_cpu_prefix cacheCode .echo cacheIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenCache before) (getTokenEchoCall before) world world [] at second
  have full := get_token_echo_prelude_execution rep code entry cs ss lower upper world
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append first second,
    full.2.2.1,full.2.2.2.1,full.2.2.2.2.1,get_token_echo_return_word entry⟩

/-- Either actual serviced echo path is a complete guarded100→105 prefix.
Both real BIOS paths/count/events and the permitted XOR AF are retained.
The same finite witnesses derive the full heap/cache/token/caller post;
there is no supplied successful echo execution or interpreter result. -/
theorem get_token_echo_witness_prefix {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (witness : GetTokenEchoFirmwareWitness before world)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    BiosExecutionPrefix (fun state => state.ip=118) witness.count before witness.out world witness.after witness.events ∧
      GetTokenEchoPost semantic before witness.out scratch token records finish := by
  have full := get_token_echo_witness_execution witness rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  refine ⟨?_,full.2.2⟩
  have entered := get_token_echo_call_prefix rep.heap code entry cs ss (by omega) upper world
  have echoRegs := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall before) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  have echoAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
  cases witness with
  | single notCr video =>
    have calledNotCr : readByteReg (getTokenEchoCall before) .al≠BitVec.ofNat 8 13 := by rw [echoAl]; exact notCr
    have output := put_char_single_prefix video entered.2.2.1 entered.2.2.2.1 layout echoCs calledNotCr
    simpa [GetTokenEchoFirmwareWitness.count,GetTokenEchoFirmwareWitness.out,
      GetTokenEchoFirmwareWitness.after,GetTokenEchoFirmwareWitness.events,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using bios_prefix_append entered.1 output.1
  | cr isCr first auxiliary second =>
    have calledCr : readByteReg (getTokenEchoCall before) .al=BitVec.ofNat 8 13 := echoAl.trans isCr
    have output := put_char_cr_complete_prefix first auxiliary second entered.2.2.1 entered.2.2.2.1 layout echoCs calledCr
    simpa [GetTokenEchoFirmwareWitness.count,GetTokenEchoFirmwareWitness.out,
      GetTokenEchoFirmwareWitness.after,GetTokenEchoFirmwareWitness.events,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using bios_prefix_append entered.1 output.1

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_call_prefix
#print axioms SectorLisp.X86.get_token_echo_witness_prefix
