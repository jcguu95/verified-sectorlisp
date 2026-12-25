import SectorLisp.X86.KeyboardBodySiteTraceKernelCheck
import SectorLisp.X86.KeyboardOriginalCursorAbiKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardAnyBody
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardBodySiteTrace
open FirmwareKeyboardSiteTrace FirmwareKeyboardActionData FirmwareKeyboardProtectedMemory
open FirmwareBoundaryDraft ContextualFirmwareDesignDraft
open FirmwareKeyboardInterruptEntryDraft

/-- Every actual first-IRET body under the original initialized handler has
exactly25 steps, preserves protected memory and advances the real private
cursor by2. No desired endpoint, service observation or Lisp result is assumed. -/
theorem any_body_effects {entered exited : State} {count : Nat}
    (loaded : HandlerCodeLoaded entered.memory) (cs : entered.segments .cs=keyboardSegment)
    (ss : entered.segments .ss=0x7c0) (entry : entered.ip=0)
    (forward : entered.flags.direction=false) (stack : (entered.regs .sp).toNat+5<65536)
    (actual : FirstIretFirmwareBody count entered exited) :
    count=25 ∧ (∀ point,SafePoint point → exited.memory point=entered.memory point) ∧
      read16 exited.memory (physical keyboardSegment 256)=read16 entered.memory (physical keyboardSegment 256)+2 := by
  obtain ⟨out,run,ip,code,decoded,sp,ss',frame,si,boot,returnIp,ds,key,keyOrigin,memory,cursor,path⟩:=
    body_return_site_path_exists loaded cs ss entry forward stack
  have nonIret : ∀ site∈bodySites,site≠.iret := by
    intro site
    cases site <;> simp [bodySites]
  have stopped : OuterIretBoundary entered out:=⟨ss',sp,decoded⟩
  have comparison:=first_iret_comparison path nonIret stopped actual rfl
  have data:=comparison.2
  simp only [DataState,Prod.mk.injEq] at data
  rcases data with ⟨regs,segments,entry',ram,direction⟩
  refine ⟨by simpa [bodySites] using comparison.1,?_,?_⟩
  · intro point safe
    rw [←ram]
    exact memory point safe
  · rw [←ram]
    exact cursor

/-- Any actual first-IRET body after the original keyboard vector's INT has
the same protected-memory and cursor effects. Original CS/DS/IP and a future
ABI endpoint are unnecessary for this handler effect theorem. -/
theorem original_any_body_effects {before exited : State} {count : Nat}
    (layout : InterruptLayout before)
    (vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory)
    (loaded : HandlerCodeLoaded before.memory) (forward : before.flags.direction=false)
    (image : Word)
    (actual : FirstIretFirmwareBody count (interruptData before (BitVec.ofNat 8 22) 2 image) exited) :
    count=25 ∧ (∀ point,SafePoint point → exited.memory point=before.memory point) ∧
      read16 exited.memory (physical keyboardSegment 256)=read16 before.memory (physical keyboardSegment 256)+2 := by
  let entered:=interruptData before (BitVec.ofNat 8 22) 2 image
  have initial:=keyboard_interrupt_loaded_first_decode layout vector loaded image
  have ss : entered.segments .ss=0x7c0:=layout.ss
  have direction : entered.flags.direction=false:=forward
  have position : (entered.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    change (before.regs .sp-BitVec.ofNat 16 6).toNat=_
    exact word_decrement_toNat _ 6 (by have lower:=layout.lower;omega)
  have stack : (entered.regs .sp).toNat+5<65536 := by
    rw [position];have upper:=layout.upper;have lower:=layout.lower;omega
  have effects:=any_body_effects initial.1 initial.2.1 ss initial.2.2.1 direction stack actual
  refine ⟨effects.1,?_,?_⟩
  · intro point safe
    have interruptMemory : entered.memory point=before.memory point := by
      apply interrupt_byte_frame layout (BitVec.ofNat 8 22) 2 image
      rcases safe with low | high
      · exact Or.inl (by omega)
      · have upper:=layout.upper;exact Or.inr (by omega)
    exact (effects.2.1 point safe).trans interruptMemory
  · exact effects.2.2.trans (congrArg (fun x : Word=>x+2)
      (FirmwareKeyboardInterruptInputRam.interrupt_cursor layout.ss image))

end SectorLisp.X86.FirmwareKeyboardAnyBody
#print axioms SectorLisp.X86.FirmwareKeyboardAnyBody.any_body_effects
#print axioms SectorLisp.X86.FirmwareKeyboardAnyBody.original_any_body_effects
