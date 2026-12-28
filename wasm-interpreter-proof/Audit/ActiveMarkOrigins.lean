import SectorLispWasm.ProjectedScopeOrigins
import SectorLispWasm.ApplicationAnyPrefix
import SectorLispWasm.ActiveLocalOrigins
import SectorLispWasm.RecordedActiveMarks

#check SectorLisp.WasmBridge.ProjectedScopeOrigins.step_origins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.step_origins

#check SectorLisp.WasmBridge.ProjectedScopeOrigins.run_origins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.run_origins

#check SectorLisp.WasmBridge.ProjectedScopeOrigins.native_body_origins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.native_body_origins

#check SectorLisp.WasmBridge.ApplicationAnyPrefix.split_prefix
#print axioms SectorLisp.WasmBridge.ApplicationAnyPrefix.split_prefix

#check SectorLisp.WasmBridge.ApplicationAnyPrefix.PreSave.no_invoke16
#print axioms SectorLisp.WasmBridge.ApplicationAnyPrefix.PreSave.no_invoke16

#check SectorLisp.WasmBridge.ApplicationAnyPrefix.entry_split
#print axioms SectorLisp.WasmBridge.ApplicationAnyPrefix.entry_split

#check SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.slice
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.slice

#check SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.origin
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.origin

#check SectorLisp.WasmBridge.ActiveLocalOrigins.split_records
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.split_records

#check SectorLisp.WasmBridge.ActiveLocalOrigins.saved_origins
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.saved_origins

#check SectorLisp.WasmBridge.ActiveLocalOrigins.saved_descendant
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.saved_descendant

#check SectorLisp.WasmBridge.RecordedActiveMarks.child_mark
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.child_mark

#check SectorLisp.WasmBridge.RecordedActiveMarks.journal_active
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.journal_active

#check SectorLisp.WasmBridge.RecordedActiveMarks.exported_journal_active
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.exported_journal_active

