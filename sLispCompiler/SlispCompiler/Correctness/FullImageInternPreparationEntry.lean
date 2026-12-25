import SlispCompiler.Correctness.FullImageInternPreparationBytes
import SlispCompiler.Correctness.FullImageInternPreparationResources
import SlispCompiler.Correctness.FullImageLiteralReturnSteps
import SectorLisp.X86.InternReaderReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual native Intern preparation/search entry; aided by Muse Spark and Codex. -/
/-- Five real native instructions save the token pointer and initialize
ordered search30 with BP=source token length+NUL, DI=0, full resources and
unchanged BIOS world. No original-runtime loaded or successful search premise. -/
theorem fullCompile_intern_preparation_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (covered : 2≤reserve) (found : lookupLabel image.labels 12=.ok target)
    (entry : before.ip=BitVec.ofNat 16 (target+12))
    (high : 32768≤scratch) (represented : ScratchTokenRep before scratch token)
    (start : (before.regs .cx).toNat=scratch)
    (finish : (before.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) :
    let out := internPreparation4 false (internSave before)
    SectorLisp.X86.BiosExecution 5 before out world world [] ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (BitVec.ofNat 16 (token.length+1))) out limit (reserve-2) ∧
      FullImageKeyboardEnvironment out world cursor ∧ ScratchTokenRep out scratch token ∧
      lookupLabel image.labels 30=.ok (target+20) ∧ out.ip=BitVec.ofNat 16 (target+20) ∧
      out.regs .sp=before.regs .sp-2 ∧ loadWord out .ss (out.regs .sp)=before.regs .cx ∧
      out.regs .bp=BitVec.ofNat 16 (token.length+1) ∧ out.regs .di=0 ∧
      (∀ reg,reg≠.sp → reg≠.bp → reg≠.di → out.regs reg=before.regs reg) ∧
      out.segments=before.segments ∧
      (∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord out .ss offset=loadWord before .ss offset) := by
  obtain ⟨actual,actualFound,base,pushWindow,moveWindow,subWindow,lastWindow,nextFound⟩ :=
    fullCompile_nativeInternPreparationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let saved := internSave before
  let first := internPreparation1 saved
  let second := internPreparation2 saved
  let third := internPreparation3 saved
  let out := internPreparation4 false saved
  have pushed := fullImage_intern_save_common compiled pre (childReserve := reserve-2) (by omega)
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have ip1 : saved.ip=BitVec.ofNat 16 (target+13) := by
    change before.ip+1=_;rw [entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 1
  have ip2 : first.ip=BitVec.ofNat 16 (target+15) := by
    change saved.ip+2=_;rw [ip1];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+13) 2
  have ip3 : second.ip=BitVec.ofNat 16 (target+17) := by
    change first.ip+2=_;rw [ip2];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+15) 2
  have ip4 : third.ip=BitVec.ofNat 16 (target+18) := by
    change second.ip+1=_;rw [ip3];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+17) 1
  have ip5 : out.ip=BitVec.ofNat 16 (target+20) := by
    change third.ip+2=_;rw [ip4];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+18) 2
  have pushStep : RuntimeCore.Step before saved :=
    fullImage_literal_one_runtime_step (target := target+12)
      (instruction := .base (.base (.core (.push (.reg .cx))))) (b0 := 0x51)
      (by omega) (by simpa only [relative] using pushWindow) pre.nativeCode pre.codeSegment entry
      (by decide) (by intro tail;cases tail <;> rfl)
  have moveStep : RuntimeCore.Step saved first :=
    fullImage_literal_two_runtime_step (target := target+13)
      (instruction := internPreparationInstruction .lengthStart) (b0 := 0x89) (b1 := 0xfd)
      (by omega) (by simpa only [relative] using moveWindow) pushed.nativeCode pushed.codeSegment ip1
      (by decide) (by decide) (by intro tail;cases tail <;> rfl)
  have subStep : RuntimeCore.Step first second :=
    fullImage_literal_two_runtime_step (target := target+15)
      (instruction := internPreparationInstruction .subtractStart) (b0 := 0x29) (b1 := 0xcd)
      (by omega) (by simpa only [relative] using subWindow) pushed.nativeCode pushed.codeSegment ip2
      (by decide) (by decide) (by intro tail;cases tail <;> rfl)
  have incWindow := congrArg (List.take 1) lastWindow
  have resetWindow := congrArg (List.drop 1) lastWindow
  have incStep : RuntimeCore.Step second third :=
    fullImage_literal_one_runtime_step (target := target+17)
      (instruction := internPreparationInstruction .includeNul) (b0 := 0x45)
      (by omega) (by simpa [relative,List.take_take] using incWindow) pushed.nativeCode pushed.codeSegment ip3
      (by decide) (by intro tail;cases tail <;> rfl)
  have resetStep : RuntimeCore.Step third out :=
    fullImage_literal_two_runtime_step (target := target+18)
      (instruction := internPreparationInstruction .resetCandidate) (b0 := 0x31) (b1 := 0xff)
      (by omega) (by simpa [relative,List.drop_take,List.drop_drop,Nat.add_assoc] using resetWindow)
      pushed.nativeCode pushed.codeSegment ip4 (by decide) (by decide) (by intro tail;cases tail <;> rfl)
  have steps : RuntimeCore.Steps 5 before out :=
    .succ pushStep (.succ moveStep (.succ subStep (.succ incStep (.succ resetStep (.zero _)))))
  have prepared := fullImage_intern_prepared_common pushed
  have cache : before.regs .di-before.regs .cx+1=BitVec.ofNat 16 (token.length+1) :=
    intern_reader_cache start finish countBound
  have savedDi : saved.regs .di=before.regs .di := rfl
  have savedCx : saved.regs .cx=before.regs .cx := rfl
  have count : out.regs .bp=BitVec.ofNat 16 (token.length+1) := by
    change (internPreparation4 false saved).regs .bp=_
    have raw : (internPreparation4 false saved).regs .bp=saved.regs .di-saved.regs .cx+1 := by intern_preparation_simp
    rw [raw,savedDi,savedCx];exact cache
  have outPre : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (BitVec.ofNat 16 (token.length+1))) out limit (reserve-2) := by
    change FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (saved.regs .di-saved.regs .cx+1)) out limit (reserve-2) at prepared
    simpa only [savedDi,savedCx,cache] using prepared
  have memory : out.memory=saved.memory := rfl
  have segments : out.segments=saved.segments := rfl
  have regs (reg : Reg) (notBp : reg≠.bp) (notDi : reg≠.di) : out.regs reg=saved.regs reg := by
    change (internPreparation4 false saved).regs reg=_
    simp [internPreparation1,internPreparation2,internPreparation3,internPreparation4,
      internPreparationInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,writeOperand,aluResult,incWordData,wordXorData,setReg,setFlags,setIp,notBp,notDi]
  have sp : out.regs .sp=before.regs .sp-2 := (regs .sp (by decide) (by decide)).trans (intern_save_registers before).1
  have savedWord : loadWord out .ss (out.regs .sp)=before.regs .cx := by
    rw [regs .sp (by decide) (by decide)]
    simpa only [loadWord,memory,segments] using intern_save_word before
  have ss : before.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : before.segments .ds=0x7c0 := by
    rw [pre.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 514≤(before.regs .sp).toNat := by have lower := pre.room.lower;omega
  have savedToken := intern_save_token represented ds ss lower pre.room.upper
    (Or.inr (by have upper := pre.room.upper;omega))
  have tokenRep : ScratchTokenRep out scratch token := by
    refine ⟨savedToken.bound,savedToken.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact savedToken.bytes i inside
    · rw [memory,segments];exact savedToken.terminator
  have queue := (keyboard.intern_save ss (by omega)).memory_frame memory
  have destination : out.regs .di=0 := by change (internPreparation4 false saved).regs .di=0;intern_preparation_simp
  refine ⟨bios_execution_base_steps steps world,outPre,queue,tokenRep,nextFound,ip5,sp,savedWord,count,destination,?_,
    segments.trans (intern_save_registers before).2.2.1,?_⟩
  · intro reg notSp notBp notDi
    exact (regs reg notBp notDi).trans ((intern_save_registers before).2.1 reg notSp)
  · intro offset above bounded
    have old := intern_save_caller_word ss lower pre.room.upper above bounded
    change loadWord saved .ss offset=loadWord before .ss offset at old
    change loadWord out .ss offset=loadWord before .ss offset
    simpa only [loadWord,memory,segments] using old
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_preparation_entry
