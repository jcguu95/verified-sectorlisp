import SectorLispWasm.ApplicationEvlisResult
namespace SectorLisp.WasmBridge.ScopeSourceLift
open Wasm IrisWasm JournalFrameOrigins

/-- Refill exactly the same label-only source context with a new result. -/
theorem refill {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (result : List AdministrativeInstruction) :
 ∃ final, LfilledInd depth hole result final := by
 induction filled with
 | lfilledBase pre code post constant => exact ⟨_,.lfilledBase pre result post constant⟩
 | lfilledRec depth pre arity continuation hole post code inner constant nested ih =>
  obtain ⟨final,filled⟩ := ih
  exact ⟨_,.lfilledRec depth pre arity continuation hole post result final constant filled⟩

/-- Lift a known store/frame-preserving leaf step using ONLY the supplied slice's
source. The new exact parent result/slice are derived instead of assuming the
old result or replaying a parent transition. -/
theorem lift {store : StoreRecord} {outer outerAfter frame after : Frame}
 {whole final code next : List AdministrativeInstruction}
 (slice : CoreSlice outer whole outerAfter final frame code after next) (result : List AdministrativeInstruction)
 (actual : Reduce store frame code store frame result) :
 ∃ parentResult, Reduce store outer whole store outer parentResult ∧
  CoreSlice outer whole outer parentResult frame code frame result := by
 induction slice generalizing result with
 | refl frame after code next => exact ⟨result,actual,.refl _ _ _ _⟩
 | label filled refilled =>
  obtain ⟨parentResult,newFill⟩ := refill filled result
  exact ⟨parentResult,Reduce.label _ _ _ _ actual
   ((lfilled_Ind_Equivalent _ _ _ _).mpr filled) ((lfilled_Ind_Equivalent _ _ _ _).mpr newFill),.label filled newFill⟩
 | «local» => exact ⟨_,Reduce.local actual,.local⟩
 | trans first second ihFirst ihSecond =>
  obtain ⟨middleResult,middleStep,middleSlice⟩ := ihSecond result actual
  obtain ⟨parentResult,parentStep,parentSlice⟩ := ihFirst middleResult middleStep
  exact ⟨parentResult,parentStep,.trans parentSlice middleSlice⟩

/-- This SAME slice source starts at the leaf invocation through all label/local
parents; unrelated child collectors cannot supply a different active opcode. -/
theorem starts {outer outerAfter frame after : Frame} {whole final code next : List AdministrativeInstruction}
 (slice : CoreSlice outer whole outerAfter final frame code after next) (depth : Nat)
 (first : firstInstr code=some (.invoke 16,depth)) :
 ∃ parentDepth, firstInstr whole=some (.invoke 16,parentDepth) := by
 induction slice generalizing depth with
 | refl frame after code next => exact ⟨depth,first⟩
 | label filled refilled =>
  exact ⟨_,starts_with_lfilled (.invoke 16) depth _ _ _ _ first ((lfilled_Ind_Equivalent _ _ _ _).mpr filled)⟩
 | «local» => exact ⟨_,first_instr_local _ (.invoke 16) depth _ _ first⟩
 | trans firstSlice secondSlice ihFirst ihSecond =>
  obtain ⟨middleDepth,middleFirst⟩ := ihSecond depth first
  exact ihFirst middleDepth middleFirst
end SectorLisp.WasmBridge.ScopeSourceLift
#print axioms SectorLisp.WasmBridge.ScopeSourceLift.refill
#print axioms SectorLisp.WasmBridge.ScopeSourceLift.lift
#print axioms SectorLisp.WasmBridge.ScopeSourceLift.starts
