import SlispCompiler.Correctness.FullImageReadCallBytes
import SlispCompiler.Correctness.FullImageReaderGuardLive
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Actual READ8 CALL9 and original caller frames; aided by Muse Spark and Codex. -/
def fullImageReadCalled (before : State) (target callee : Nat) : State :=
  fullImageGetTokenRawCalled before (target+6) callee

/-- Near CALL writes only its two-byte slot below the current SP; every
bounded original caller word at or above that SP survives. -/
theorem fullImageReadCalled_caller_word {before : State} {target callee : Nat} {offset : Word}
    (ss : before.segments .ss=0x7c0) (lower : 2≤(before.regs .sp).toNat)
    (bounded : offset.toNat+1<65536) (outside : (before.regs .sp).toNat≤offset.toNat) :
    loadWord (fullImageReadCalled before target callee) .ss offset=loadWord before .ss offset := by
  have stack : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+(before.regs .sp).toNat-2 := by rw [ss,physical_boot_toNat,stack];omega
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next := address_next_toNat (show (physical (before.segments .ss) offset).toNat+1<1048576 by rw [point];omega)
  have byte (p : Address) (high : 31744+(before.regs .sp).toNat≤p.toNat) :
      (fullImageReadCalled before target callee).memory p=before.memory p := by
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) (before.ip+3) p=_
    exact write16_interval_frame (lower := 31744+(before.regs .sp).toNat-2)
      (upper := 31744+(before.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) (Or.inr high)
  have first := byte (physical (before.segments .ss) offset) (by rw [point];omega)
  have second := byte (physical (before.segments .ss) offset+1) (by rw [next,point];omega)
  have segments : (fullImageReadCalled before target callee).segments=before.segments := rfl
  unfold loadWord read16
  rw [segments,first,second]

/-- Current full-image code constructs the true native8 CALL9 endpoint, with
exact return8+15, reserve minus two, unchanged BIOS world and original caller
words. There is no supplied successful child execution or frozen RAM. -/
theorem fullCompile_read_native_call {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor) (covered : 2≤reserve)
    (found : lookupLabel image.labels 8=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+12)) :
    ∃ callee, lookupLabel image.labels 9=.ok callee ∧
      RuntimeCore.Step before (fullImageReadCalled before target callee) ∧
      SectorLisp.X86.BiosExecution 1 before (fullImageReadCalled before target callee) world world [] ∧
      FullImageExecutionPre image semantic (fullImageReadCalled before target callee) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageReadCalled before target callee) world cursor ∧
      (fullImageReadCalled before target callee).ip=BitVec.ofNat 16 callee ∧
      (fullImageReadCalled before target callee).regs .sp=before.regs .sp-2 ∧
      loadWord (fullImageReadCalled before target callee) .ss ((fullImageReadCalled before target callee).regs .sp)=BitVec.ofNat 16 (target+15) ∧
      (∀ reg, reg≠.sp → (fullImageReadCalled before target callee).regs reg=before.regs reg) ∧
      (fullImageReadCalled before target callee).segments=before.segments ∧
      (fullImageReadCalled before target callee).flags=before.flags ∧
      (∀ offset : Word, offset.toNat+1<65536 → (before.regs .sp).toNat≤offset.toNat →
        loadWord (fullImageReadCalled before target callee) .ss offset=loadWord before .ss offset) ∧
      loadWord (fullImageReadCalled before target callee) .ds 0xfffc=loadWord before .ds 0xfffc := by
  obtain ⟨actual,callee,actualFound,calleeFound,base,window⟩ := fullCompile_nativeReadCallCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let displacement := (callee+65536-(target+15))%65536
  have small : displacement<65536 := Nat.mod_lt _ (by decide)
  have bytes : displacement%256+256*(displacement/256%256)=displacement := by omega
  have step : RuntimeCore.Step before (fullImageReadCalled before target callee) :=
    fullImage_literal_three_runtime_step (target := target+12)
      (instruction := nativeGetTokenRawCallInstruction (target+6) callee)
      (b0 := 0xe8) (b1 := displacement%256) (b2 := displacement/256%256)
      (by omega) (by simpa [relativeBytes,wordBytes,displacement] using window)
      pre.nativeCode pre.codeSegment entry (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by
        intro tail
        have core : SectorLisp.X86.decode ([0xe8,displacement%256,displacement/256%256]++tail)=
            some (.callRelative (BitVec.ofNat 16 displacement),3) := by
          change some (SectorLisp.X86.Instruction.callRelative (BitVec.ofNat 16 (displacement%256+256*(displacement/256%256))),3)=_
          rw [bytes]
        unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode FullCore.decode
          nativeGetTokenRawCallInstruction nativeGetTokenRawCallDisplacement
        rw [core])
  have preOut := fullImage_getToken_raw_call_common (target := target+6) (rawTarget := callee)
    compiled pre (childReserve := reserve-2) (by omega)
  have ss : before.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : before.segments .ds=0x7c0 := by
    rw [pre.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.regs .sp).toNat := by have lower := pre.room.lower;omega
  have queue := keyboard.raw_call (target := target+6) (rawTarget := callee) ss lower
  have lengthEq := congrArg List.length window
  simp [relativeBytes,wordBytes] at lengthEq
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have callBound : (target+6)+9≤65536 := by omega
  obtain ⟨actual9,actual9Found,base9,window9⟩ := fullCompile_nativeGetTokenGuardNormalCode compiled
  have same9 : actual9=callee := by rw [calleeFound] at actual9Found;exact (Except.ok.inj actual9Found).symm
  subst actual9
  have length9 := congrArg List.length window9
  simp at length9
  have calleeBound : callee<65536 := by omega
  have ip : before.ip=BitVec.ofNat 16 ((target+6)+6) := by simpa [Nat.add_assoc] using entry
  have regs (reg : Reg) (different : reg≠.sp) : (fullImageReadCalled before target callee).regs reg=before.regs reg := by
    simp [fullImageReadCalled,fullImageGetTokenRawCalled,nativeGetTokenRawCallInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg,storeWord,setMemory,different]
  have words (offset : Word) (bounded : offset.toNat+1<65536) (outside : (before.regs .sp).toNat≤offset.toNat) :=
    fullImageReadCalled_caller_word (target := target) (callee := callee) ss lower bounded outside
  have boundary := words (0xfffc : Word) (by decide)
    (by have upper := pre.room.upper;change (before.regs .sp).toNat≤65532;omega)
  have outSegments : (fullImageReadCalled before target callee).segments=before.segments := rfl
  refine ⟨callee,calleeFound,step,bios_execution_base_steps (.succ step (.zero _)) world,preOut,queue,
    fullImageGetTokenRawCalled_ip callBound calleeBound ip,fullImageGetTokenRawCalled_sp,
    ?_,regs,outSegments,by rfl,?_,?_⟩
  · simpa [fullImageReadCalled,Nat.add_assoc] using fullImageGetTokenRawCalled_returnWord (rawTarget := callee) ip
  · intro offset bounded outside;exact words offset bounded outside
  · simpa only [loadWord,outSegments,ds,ss] using boundary
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageReadCalled_caller_word
#print axioms SlispCompiler.Correctness.fullCompile_read_native_call
