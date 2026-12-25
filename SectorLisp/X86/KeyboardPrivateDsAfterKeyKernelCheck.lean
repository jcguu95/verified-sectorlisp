import SectorLisp.X86.KeyboardCommitKeyKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardPrivateDsAfterKey
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft

/-- Actual IP18/IP19 return DS from the input array to private firmware RAM.
This supplies the missing link between LODSW and the cursor/key stores. -/
structure PrivateDsAfterKeyPost (before out : State) : Prop where
  cpu : ArchitectureCore.Steps 2 before out
  code : HandlerCodeLoaded out.memory
  entry : out.ip=BitVec.ofNat 16 20
  registers : out.regs=before.regs
  segments : ∀ segment, segment≠.ds → out.segments segment=before.segments segment
  ds : out.segments .ds=keyboardSegment
  direction : out.flags.direction=before.flags.direction
  memory : out.memory=write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) keyboardSegment

theorem private_ds_after_key_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0)
    (entry : before.ip=BitVec.ofNat 16 18) (pushAuxiliary popAuxiliary : Bool) :
    PrivateDsAfterKeyPost before (popDsState pushAuxiliary popAuxiliary before) := by
  have consumed := handler_site_fetch_prefix loaded cs .push_private_cs entry
  change (fetch before).take 1=[0x0e] at consumed
  have decodedPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x0e]++suffix)=some (.pushSegment .cs,1) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := decodedPrefix ((fetch before).drop 1)
  rw [← consumed,List.take_append_drop] at decoded
  have push : RuntimeCore.Step before (pushCsState pushAuxiliary before) := by
    refine ⟨pushAuxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,pushCsState]
  have pushCode : HandlerCodeLoaded (pushCsState pushAuxiliary before).memory := by
    change HandlerCodeLoaded (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) (before.segments .cs))
    rw [ss]
    exact handler_loaded_boot_word loaded _ _
  have pushCs : (pushCsState pushAuxiliary before).segments .cs=keyboardSegment := cs
  have pushIp : (pushCsState pushAuxiliary before).ip=BitVec.ofNat 16 19 := by
    change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 19
    rw [entry] <;> rfl
  have popConsumed := handler_site_fetch_prefix pushCode pushCs .pop_private_ds_after_key pushIp
  change (fetch (pushCsState pushAuxiliary before)).take 1=[0x1f] at popConsumed
  have popPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x1f]++suffix)=some (.popSegment .ds,1) := by
    intro suffix
    cases suffix <;> rfl
  have popDecoded := popPrefix ((fetch (pushCsState pushAuxiliary before)).drop 1)
  rw [← popConsumed,List.take_append_drop] at popDecoded
  have pop : RuntimeCore.Step (pushCsState pushAuxiliary before) (popDsState pushAuxiliary popAuxiliary before) := by
    refine ⟨popAuxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,popDecoded,popDsState]
  have stack : (popDsState pushAuxiliary popAuxiliary before).regs .sp=before.regs .sp := by
    change (before.regs .sp-BitVec.ofNat 16 2)+BitVec.ofNat 16 2=before.regs .sp
    exact BitVec.sub_add_cancel _ _
  refine ⟨.succ (ArchitectureCore.base_step_lift push)
      (.succ (ArchitectureCore.base_step_lift pop) (.zero _)),?_,?_,?_,?_,?_,rfl,?_⟩
  · change HandlerCodeLoaded (pushCsState pushAuxiliary before).memory
    exact pushCode
  · change (pushCsState pushAuxiliary before).ip+BitVec.ofNat 16 1=BitVec.ofNat 16 20
    rw [pushIp] <;> rfl
  · funext register
    cases register <;> try rfl
    exact stack
  · intro segment different
    change (if segment=.ds then loadWord (pushCsState pushAuxiliary before) .ss
      ((pushCsState pushAuxiliary before).regs .sp) else before.segments segment)=before.segments segment
    exact if_neg different
  · change loadWord (pushCsState pushAuxiliary before) .ss
      ((pushCsState pushAuxiliary before).regs .sp)=keyboardSegment
    exact (push_cs_readback pushAuxiliary before).trans cs
  · change write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) (before.segments .cs)=_
    rw [cs]

end SectorLisp.X86.FirmwareKeyboardPrivateDsAfterKey
#print axioms SectorLisp.X86.FirmwareKeyboardPrivateDsAfterKey.private_ds_after_key_actual
