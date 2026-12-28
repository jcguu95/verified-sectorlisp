import SectorLispWasm.CallerOpcodeExit
import SectorLispWasm.RequireCountReturn
import SectorLispWasm.RequireZeroBarrier
import SectorLispWasm.RequireGuardValue
import SectorLispWasm.AllocGuardCount

#check SectorLisp.WasmBridge.CallerOpcodeExit.Source.first
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.Source.first

#check SectorLisp.WasmBridge.CallerOpcodeExit.no_child
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_child

#check SectorLisp.WasmBridge.CallerOpcodeExit.no_labeled_child
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_labeled_child

#check SectorLisp.WasmBridge.CallerOpcodeExit.projected_exit
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_exit

#check SectorLisp.WasmBridge.CallerOpcodeExit.no_trapped_source
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_trapped_source

#check SectorLisp.WasmBridge.CallerOpcodeExit.projected_values
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_values

#check SectorLisp.WasmBridge.CallerOpcodeExit.projected_void
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_void

#check SectorLisp.WasmBridge.CallerOpcodeExit.count_write_source
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.count_write_source

#check SectorLisp.WasmBridge.RequireCountReturn.call_return
#print axioms SectorLisp.WasmBridge.RequireCountReturn.call_return

#check SectorLisp.WasmBridge.RequireZeroBarrier.abort_no_step
#print axioms SectorLisp.WasmBridge.RequireZeroBarrier.abort_no_step

#check SectorLisp.WasmBridge.RequireZeroBarrier.zero_no_write
#print axioms SectorLisp.WasmBridge.RequireZeroBarrier.zero_no_write

#check SectorLisp.WasmBridge.RequireGuardValue.call_nonzero
#print axioms SectorLisp.WasmBridge.RequireGuardValue.call_nonzero

#check SectorLisp.WasmBridge.AllocGuardCount.comparison_count_bound
#print axioms SectorLisp.WasmBridge.AllocGuardCount.comparison_count_bound

