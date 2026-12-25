import SectorLisp.X86.RuntimeEvalRep
import SectorLisp.X86.PrintArgumentsEvalMemory

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- A represented carried symbol scan supplies all PRINT names/NUL bytes.
The actual input context and byte budget remain independent resources. -/
theorem runtime_rep_print_resources {context : PrintContext} {semantic : RuntimeEvalState}
    {before : State} {reserve : Nat} (rep : RuntimeEvalRep semantic before)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (bx : before.regs .bx=2) (contextRep : PrintContextRep context before)
    (lower : 512+reserve≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separate : semantic.finish≤(before.regs .sp).toNat-reserve) :
    PrintMachineResources context semantic.eval (runtimeNames semantic) reserve before := by
  refine ⟨code,rep.evaluation.heap,cs,ss,direction,bx,contextRep,lower,upper,?_⟩
  intro offset name found
  have table := symbol_scan_to_table rep.symbols offset name found
  exact ⟨table.2,by have extent := table.1; omega⟩

/-- The complete PRINT frame preserves the whole writable symbol scan,
including the empty record at the frontier used by the next Intern. -/
theorem print_arguments_symbol_scan_frame {context : PrintContext} {reserve start finish : Nat}
    {records : List (Nat × List Byte)} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {world after : BiosWorld}
    (scan : SymbolScanRep before start records finish) (ds : before.segments .ds=0x7c0)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (separate : finish<(before.regs .sp).toNat-reserve) : SymbolScanRep out start records finish := by
  apply symbol_scan_frame scan
  intro offset bound
  rw [post.segments]
  have bounded := scan.bounded
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩

/-- A genuine PRINT return preserves both the evaluator representation
and carried name table while updating precisely the semantic teletype world. -/
theorem runtime_print_return_rep {context : PrintContext} {semantic : RuntimeEvalState}
    {reserve : Nat} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {world after : BiosWorld} (rep : RuntimeEvalRep semantic before)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (separate : semantic.finish<(before.regs .sp).toNat-reserve) :
    RuntimeEvalRep (runtimePrinted semantic requests) out := by
  have evaluated := print_arguments_eval_memory rep.evaluation post upper fields
  exact ⟨⟨evaluated.heap,evaluated.atomic,evaluated.cache⟩,
    print_arguments_symbol_scan_frame rep.symbols rep.evaluation.heap.ds post separate⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_rep_print_resources
#print axioms SectorLisp.X86.print_arguments_symbol_scan_frame
#print axioms SectorLisp.X86.runtime_print_return_rep
