import SlispCompiler.Correctness.FullImageNativeCallExecutionResources
import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The real CALL preserves the input BP; original source cache resources are
transported only in the declared BP view. aided by Muse Spark and Codex. -/
theorem fullImage_native_call_cache_view (displacement cache : Word) (before : State) :
    setReg (fullImageRamNearCallArch displacement before) .bp cache =
      fullImageRamNearCallArch displacement (setReg before .bp cache) := by
  cases before
  simp only [fullImageRamNearCallArch,execute,setReg,setIp,storeWord,setMemory]
  congr 1
  funext reg
  cases reg <;> rfl

theorem fullImage_native_call_execution_cache_view (displacement cache : Word)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : State} {limit reserve childReserve : Nat}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (setReg before .bp cache) limit reserve)
    (covered : 2+childReserve≤reserve) :
    FullImageExecutionPre image semantic
      (setReg (fullImageRamNearCallArch displacement before) .bp cache) limit childReserve := by
  rw [fullImage_native_call_cache_view]
  exact fullImage_native_call_execution_common displacement compiled pre covered

theorem fullImage_native_call_token_keyboard (displacement : Word)
    {before : State} {world : BiosWorld} {keyboardCursor : Word} {scratch : Nat} {token : List Byte}
    (keyboard : FullImageKeyboardEnvironment before world keyboardCursor)
    (tokenRep : TokenPrefixRep before scratch token)
    (ss : before.segments .ss=0x7c0) (ds : before.segments .ds=0x7c0)
    (lower : 2≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (high : 32768≤scratch) :
    TokenPrefixRep (fullImageRamNearCallArch displacement before) scratch token ∧
    FullImageKeyboardEnvironment (fullImageRamNearCallArch displacement before) world keyboardCursor := by
  let stored := storeWord before .ss (before.regs .sp-2) (before.ip+3)
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+(before.regs .sp).toNat-2 := by rw [ss,physical_boot_toNat,offset];omega
  have frame : FullImageScratchFrame before stored 2 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro point outside
    change write16 _ _ _ point=_
    exact write16_interval_frame
      (lower:=31744+(before.regs .sp).toNat-2) (upper:=31744+(before.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) outside
  have memory : (fullImageRamNearCallArch displacement before).memory=stored.memory := rfl
  have segments : (fullImageRamNearCallArch displacement before).segments=before.segments := rfl
  refine ⟨⟨tokenRep.bound,tokenRep.nonzero,?_⟩,
    (keyboard.scratch_frame frame lower rfl).memory_frame memory⟩
  intro i inside
  have bounded : scratch+i<65536 := by have h:=tokenRep.bound;omega
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,physical_boot_toNat];simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded,Nat.add_assoc]
  rw [segments,memory,frame.bytes _ (Or.inr (by rw [point];omega))]
  exact tokenRep.bytes i inside
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_call_cache_view
#print axioms SlispCompiler.Correctness.fullImage_native_call_execution_cache_view
#print axioms SlispCompiler.Correctness.fullImage_native_call_token_keyboard
