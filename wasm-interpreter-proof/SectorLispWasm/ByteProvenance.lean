import SectorLispWasm.ModuleImage
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.ModuleInitialization
/-- The flat input exactly equals the preserved72-block shipped4604-byte image.
This proves byte provenance, independently of the still-open whole decoding proof. -/
theorem current_bytes : EvconRepairBinary.bytes=ModuleImage.bytes := by decide_cbv
end SectorLisp.WasmBridge.ModuleInitialization
#print axioms SectorLisp.WasmBridge.ModuleInitialization.current_bytes
