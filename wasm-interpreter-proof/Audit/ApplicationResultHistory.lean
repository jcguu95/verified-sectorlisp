import SectorLispWasm.ApplicationChildExit
import SectorLispWasm.ApplicationTrapHistory
import SectorLispWasm.ApplicationChildReturn
import SectorLispWasm.CollectorLocalWrite
import SectorLispWasm.ApplicationEvlisResult
import SectorLispWasm.RecordedApplicationResult

#check SectorLisp.WasmBridge.ApplicationChildExit.direct_source
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.direct_source

#check SectorLisp.WasmBridge.ApplicationChildExit.no_direct_child
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.no_direct_child

#check SectorLisp.WasmBridge.ApplicationChildExit.no_direct_labeled_child
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.no_direct_labeled_child

#check SectorLisp.WasmBridge.ApplicationChildExit.append
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.append

#check SectorLisp.WasmBridge.ApplicationChildExit.projected_exit
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.projected_exit

#check SectorLisp.WasmBridge.ApplicationTrapHistory.host_first
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.host_first

#check SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.first
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.first

#check SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.reduce
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.reduce

#check SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.step
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.step

#check SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.run
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.run

#check SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.no_direct
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.no_direct

#check SectorLisp.WasmBridge.ApplicationTrapHistory.projected_no_direct
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.projected_no_direct

#check SectorLisp.WasmBridge.ApplicationChildReturn.projected_values
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.projected_values

#check SectorLisp.WasmBridge.ApplicationChildReturn.projected_one
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.projected_one

#check SectorLisp.WasmBridge.ApplicationChildReturn.return_embedding
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.return_embedding

#check SectorLisp.WasmBridge.CollectorLocalWrite.bound
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.bound

#check SectorLisp.WasmBridge.CollectorLocalWrite.reduce_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.reduce_write

#check SectorLisp.WasmBridge.CollectorLocalWrite.labeled_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.labeled_write

#check SectorLisp.WasmBridge.CollectorLocalWrite.browser_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.browser_write

#check SectorLisp.WasmBridge.CollectorLocalWrite.browser_slot
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.browser_slot

#check SectorLisp.WasmBridge.ApplicationEvlisResult.saved_return
#print axioms SectorLisp.WasmBridge.ApplicationEvlisResult.saved_return

#check SectorLisp.WasmBridge.ApplicationEvlisResult.saved_write4
#print axioms SectorLisp.WasmBridge.ApplicationEvlisResult.saved_write4

#check SectorLisp.WasmBridge.RecordedApplicationResult.journal_result
#print axioms SectorLisp.WasmBridge.RecordedApplicationResult.journal_result

#check SectorLisp.WasmBridge.RecordedApplicationResult.exported_journal_result
#print axioms SectorLisp.WasmBridge.RecordedApplicationResult.exported_journal_result
