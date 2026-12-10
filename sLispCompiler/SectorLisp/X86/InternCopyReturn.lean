import SectorLisp.X86.InternCopyFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def internRestoreFrontier (st : State) := execute (.pop .cx) 1 (internCopy st)
def internCopyReturn (st : State) := execute .ret 1 (internRestoreFrontier st)

structure InternCopyReturnPost (before out : State) : Prop where
  result : out.regs .ax = before.regs .ax
  restored : out.regs .cx = loadWord before .ss (before.regs .sp)
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  stack : out.regs .sp = before.regs .sp+4
  memory : out.memory = (internCopy before).memory
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  registers : ∀ reg, reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → out.regs reg = before.regs reg
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- REP219 actually writes the new name; POPCX221 restores its saved word;
RET222 reads the next actual caller slot. All three consumed-byte instructions
are proved with copied-code/stack frames and one common exact instruction count.
No desired saved pointer, return address, primitive output or copy post-state
is assumed. The copied-table/fullheap representation is a separate composition. -/
theorem intern_copy_return_execution {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (cs : st.segments .cs = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    (codeSeparate : 471 ≤ finish) (stackSeparate : finish+length+1 ≤ (st.regs .sp).toNat)
    (stackBound : (st.regs .sp).toNat+3 < 32768)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 219) (world : BiosWorld) :
    ArchitectureCore.Steps 3 st (internCopyReturn st) ∧ BiosExecution 3 st (internCopyReturn st) world world [] ∧
      RuntimeCodeLoaded (internCopyReturn st) ∧ InternCopyReturnPost st (internCopyReturn st) ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → BiosExecution 3 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ InternCopyReturnPost st actual) := by
  have frame := intern_copy_data_frame st
  have copySp : (internCopy st).regs .sp = st.regs .sp := frame.1 .sp (by decide) (by decide) (by decide)
  have popSp : (internRestoreFrontier st).regs .sp = st.regs .sp+2 := by
    change (internCopy st).regs .sp+2=st.regs .sp+2
    rw [copySp]
  have copyCode := intern_copy_runtime_loaded loaded cs source destination count forward ds es sourceEnd destinationEnd codeSeparate
  have popCode : RuntimeCodeLoaded (internRestoreFrontier st) := copyCode
  have outCode : RuntimeCodeLoaded (internCopyReturn st) := popCode
  have copyIp : (internCopy st).ip = 221 := by
    rw [internCopy,execute_repMovsb]
    change st.ip+2=221
    rw [entry]
    rfl
  have popIp : (internRestoreFrontier st).ip = 222 := by
    change (internCopy st).ip+1=222
    rw [copyIp]
    rfl
  have copyStep : FullCore.step st = some (internCopy st) := by
    apply FullCore.runtime_step_window (instruction := .core .repMovsb) (length := 2)
      loaded 219 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have popStep : FullCore.step (internCopy st) = some (internRestoreFrontier st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .cx)) (length := 1)
      copyCode 221 1 copyIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have returnStep : FullCore.step (internRestoreFrontier st) = some (internCopyReturn st) := by
    apply FullCore.runtime_step_window (instruction := .core .ret) (length := 1)
      popCode 222 1 popIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 3 st (internCopyReturn st) := .succ copyStep (.succ popStep (.succ returnStep (.zero _)))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have plusTwo : (st.regs .sp+2).toNat = (st.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have saved := intern_copy_stack_word source destination count forward ds es ss sourceEnd destinationEnd
    (offset := st.regs .sp) stackSeparate (by omega)
  have caller := intern_copy_stack_word source destination count forward ds es ss sourceEnd destinationEnd
    (offset := st.regs .sp+2) (by rw [plusTwo]; omega) (by rw [plusTwo]; omega)
  have post : InternCopyReturnPost st (internCopyReturn st) := by
    refine ⟨frame.1 .ax (by decide) (by decide) (by decide),?_,?_,?_,rfl,frame.2.1,frame.2.2,?_,?_⟩
    · change loadWord (internCopy st) .ss ((internCopy st).regs .sp) = _
      rw [copySp]
      exact saved
    · change loadWord (internRestoreFrontier st) .ss ((internRestoreFrontier st).regs .sp) = _
      rw [popSp]
      exact caller
    · change (internRestoreFrontier st).regs .sp+2=st.regs .sp+4
      rw [popSp,BitVec.add_assoc]
      rfl
    · intro reg notCx notSp notSi notDi
      have other : (internCopyReturn st).regs reg = (internCopy st).regs reg := by
        simp [internCopyReturn,internRestoreFrontier,SectorLisp.X86.execute,setReg,setIp,notCx,notSp]
      exact other.trans (frame.1 reg notSi notDi notCx)
    · intro offset above bounded
      exact intern_copy_stack_word source destination count forward ds es ss sourceEnd destinationEnd
        (by omega) bounded
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,outCode,post,fun actual observed => by
    rw [ArchitectureCore.full_trace_exact full observed]
    exact ⟨bios,outCode,post⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_copy_return_execution
