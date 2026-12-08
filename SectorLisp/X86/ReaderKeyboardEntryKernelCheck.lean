import SectorLisp.X86.KeyboardProgramKernelCheck
import SectorLisp.X86.GetTokenLoopPrefix
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86.FirmwareKeyboardEntryBridgeDraft

open FirmwareKeyboardProgramDraft

/- UNCOMPILED bridge from the original full token-loop invariant to the actual
CPU prefix endpoint. No completed Read, keyboard answer, firmware body, or
chosen child endpoint/count is a premise. -/

theorem token_prefix_keyboard_entry {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps (tokenLoopPrefixCount (readByteReg before .dl))
      before (tokenLoopPrefixState auxiliary before) ∧
    BiosExecution (tokenLoopPrefixCount (readByteReg before .dl))
      before (tokenLoopPrefixState auxiliary before) world world [] ∧
    RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
    KeyboardOriginalEntry (tokenLoopPrefixState auxiliary before) ∧
    (tokenLoopPrefixState auxiliary before).regs .ax=0 ∧
    TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before)
      scratch token records finish := by
  have room : scratch+token.length+1<65536 := token_loop_ready_room ready
  obtain ⟨cpu,bios,code,post⟩ := get_token_loop_prefix_execution
    ready.representation ready.prefix ready.symbols ready.destination room ready.heapSeparate
    ready.code entry ready.forward ready.cs ready.es ready.ss auxiliary world
  have ds : (tokenLoopPrefixState auxiliary before).segments .ds=0x7c0 :=
    (congrFun post.segments .ds).trans ready.representation.heap.ds
  have cs : (tokenLoopPrefixState auxiliary before).segments .cs=0x7c0 :=
    (congrFun post.segments .cs).trans ready.cs
  have ss : (tokenLoopPrefixState auxiliary before).segments .ss=0x7c0 :=
    (congrFun post.segments .ss).trans ready.ss
  have sp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    post.registers .sp (by decide) (by decide) (by decide)
  have layout : InterruptLayout (tokenLoopPrefixState auxiliary before) := by
    refine ⟨ss,?_,?_⟩
    · rw [sp]
      have lower := ready.lower
      omega
    · rw [sp]
      exact ready.upper
  have keyboardEntry : KeyboardOriginalEntry (tokenLoopPrefixState auxiliary before) := by
    refine ⟨post.entry.trans (by decide),ds.trans (by decide),cs.trans (by decide),
      ss.trans (by decide),post.direction.trans ready.forward,layout⟩
  exact ⟨cpu,bios,code,keyboardEntry,post.function,post⟩

/-- The operational entry facts are all consequences of the same actual
prefix, retaining the original semantic state and full resource premises. -/
theorem token_prefix_keyboard_entry_facts {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (world : BiosWorld) :
    RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
    KeyboardOriginalEntry (tokenLoopPrefixState auxiliary before) ∧
    (tokenLoopPrefixState auxiliary before).regs .ax=0 := by
  have run := token_prefix_keyboard_entry ready entry auxiliary world
  exact ⟨run.2.2.1,run.2.2.2.1,run.2.2.2.2.1⟩

end SectorLisp.X86.FirmwareKeyboardEntryBridgeDraft

#print axioms SectorLisp.X86.FirmwareKeyboardEntryBridgeDraft.token_prefix_keyboard_entry
#print axioms SectorLisp.X86.FirmwareKeyboardEntryBridgeDraft.token_prefix_keyboard_entry_facts
