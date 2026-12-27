import SectorLispWasm.RepairedPrintAtomRegisters
import SectorLispWasm.RepairedPrintWordDecode

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader

/-- The exact typed counterpart of silently clearing AL, AFTER decoding an
admitted canonical PRINT pointer. It does not assert identity with old aliases. -/
def clearPrintPointer : Ptr → Ptr
  | .atom symbol => .atom (256*(symbol/256))
  | .cell index => .cell (64*(index/64))

/-- Silent AL clearing preserves canonical width and heap liveness and computes
its exact 16-bit encoding. Only this returned pointer must fit; no whole heap
bound or arbitrary raw cell alignment is assumed. -/
theorem print_clear_pointer {next : Nat} {pointer : Ptr} (fits : PrintResultFits pointer)
    (live : X86.PtrInHeap next pointer) :
    PrintResultFits (clearPrintPointer pointer) ∧ X86.PtrInHeap next (clearPrintPointer pointer) ∧
      X86.encodePtr (clearPrintPointer pointer)=AssemblyPrinter.replaceLow (X86.encodePtr pointer) 0 := by
  cases pointer with
  | atom symbol =>
    change symbol<32768 at fits
    have rounded : 256*(symbol/256)≤symbol := by omega
    refine ⟨by change 256*(symbol/256)<32768;omega,by change 256*(symbol/256)<32768;omega,?_⟩
    simp only [clearPrintPointer,X86.encodePtr,AssemblyPrinter.replaceLow,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : symbol<65536)]
    rfl
  | cell index =>
    change index<8192 at fits
    change index<next at live
    have rounded : 64*(index/64)≤index := by omega
    refine ⟨by change 64*(index/64)<8192;omega,by change 64*(index/64)<next;omega,?_⟩
    simp only [clearPrintPointer,X86.encodePtr,X86.encodeCell,AssemblyPrinter.replaceLow,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 32768+4*index<65536)]
    have quotient : (32768+4*index)/256=128+index/64 := by omega
    rw [quotient]
    congr 1
    change 32768+4*(64*(index/64))=256*(128+index/64)+(0 : X86.Byte).toNat
    have zero : (0 : X86.Byte).toNat=0 := rfl
    rw [zero]
    omega

/-- ANY live original environment word, including a large cell alias, derives a
canonical live cleared pointer and the exact cleared AX. The original alias is
retained as input rather than assumed to equal the decoded/cleared result. -/
theorem print_cleared_environment_pointer {next : Nat} {environment : Ptr}
    (live : X86.PtrInHeap next environment) :
    PrintResultFits (clearPrintPointer (decodePrintWord (X86.encodePtr environment))) ∧
      X86.PtrInHeap next (clearPrintPointer (decodePrintWord (X86.encodePtr environment))) ∧
      X86.encodePtr (clearPrintPointer (decodePrintWord (X86.encodePtr environment)))=
        AssemblyPrinter.replaceLow (X86.encodePtr environment) 0 := by
  obtain ⟨fits,valid,same⟩:=decode_print_pointer live
  obtain ⟨clearFits,clearLive,encoding⟩:=print_clear_pointer fits valid
  exact ⟨clearFits,clearLive,encoding.trans (congrArg (fun word=>AssemblyPrinter.replaceLow word 0) same)⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_clear_pointer
#print axioms SectorLisp.WasmBridge.RawGcBoundary.print_cleared_environment_pointer
