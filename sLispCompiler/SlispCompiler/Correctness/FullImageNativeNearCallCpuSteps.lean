import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
import SlispCompiler.Correctness.FullImageRamNearCallData
import SectorLisp.X86.GcStack
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
set_option maxRecDepth 262144

/-- Actual three-byte CALL decoder and stack action, independent of a fixed runtime site.
Aided by Muse Spark and Codex. -/
def nativeNearCallInstruction (site target : Nat) : RuntimeCore.Instruction :=
  .base (.base (.core (.callRelative (BitVec.ofNat 16 (target+65536-(site+3))))))

def nativeNearCallByte (site target index : Nat) : Byte :=
  BitVec.ofNat 8
    (([0xe8] ++ relativeBytes target (site+3))[index]?.getD 0)

theorem fetch_native_nearCall {image : Image} {machine : State}
    {site target : Nat}
    (loaded : NativeSourceLiteralLoaded image machine site ([0xe8]++relativeBytes target (site+3)))
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 site) :
    (fetch machine).take 3 =
      [0xe8] ++ relativeBytes target (site+3) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 site + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (site+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1,address 2]
  have selected (i : Nat) (bound : i < 3) :
      (([0xe8] ++ relativeBytes target (site+3)).map
        (BitVec.ofNat 8))[i]? =
          some (nativeNearCallByte site target i) := by
    have sourceBound : i <
        ([0xe8] ++ relativeBytes target (site+3)).length := by
      simpa [relativeBytes,wordBytes] using bound
    rw [List.getElem?_map,List.getElem?_eq_getElem sourceBound]
    simp only [Option.map_some,nativeNearCallByte]
    rw [List.getElem?_eq_getElem sourceBound]
    rfl
  rw [loaded 0 _ (selected 0 (by omega)),
    loaded 1 _ (selected 1 (by omega)),
    loaded 2 _ (selected 2 (by omega))]
  simp [nativeNearCallByte,relativeBytes,wordBytes,BitVec.toNat_ofNat]


theorem native_nearCall_prefix_decode (site target : Nat) (suffix : List Nat) :
    RuntimeCore.decode ([0xe8]++relativeBytes target (site+3)++suffix)=
      some (nativeNearCallInstruction site target,3) := by
  let displacement := (target+65536-(site+3))%65536
  have assembled : BitVec.ofNat 16 (displacement%256+256*(displacement/256%256))=
      BitVec.ofNat 16 (target+65536-(site+3)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  unfold relativeBytes
  change RuntimeCore.decode (0xe8::displacement%256::displacement/256%256::suffix)=_
  simp [RuntimeCore.decode,LogicCore.decode,FullCore.decode,SectorLisp.X86.decode,nativeNearCallInstruction,assembled]

theorem native_nearCall_step {image : Image} {st : State} {site target : Nat}
    (loaded : NativeSourceLiteralLoaded image st site ([0xe8]++relativeBytes target (site+3)))
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.callRelative (BitVec.ofNat 16 (target+65536-(site+3)))) 3 st) := by
  have fetched := fetch_native_nearCall loaded cs entry
  have decoded := native_nearCall_prefix_decode site target ((fetch st).drop 3)
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,decoded,nativeNearCallInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute]⟩

/-- Exact CALL state: SS:SP−2 receives the actual next IP and the destination is resolved modulo16 bits. -/
def nativeNearCallState (st : State) (site target : Nat) : State :=
  setIp (storeWord (setReg (setIp st (BitVec.ofNat 16 (site+3))) .sp (st.regs .sp-2))
    .ss (st.regs .sp-2) (BitVec.ofNat 16 (site+3))) (BitVec.ofNat 16 target)

theorem native_nearCall_execute {st : State} {site target : Nat}
    (bound : site+3≤65536) (entry : st.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.execute (.callRelative (BitVec.ofNat 16 (target+65536-(site+3)))) 3 st=
      nativeNearCallState st site target := by
  have next : st.ip+3=BitVec.ofNat 16 (site+3) := by rw [entry];exact BitVec.ofNat_add_ofNat site 3
  have destination := resolvedRuntimePatch_execute_ip st site target bound entry
  change st.ip+3+BitVec.ofNat 16 (target+65536-(site+3))=BitVec.ofNat 16 target at destination
  simp only [SectorLisp.X86.execute]
  change setIp (storeWord (setReg (setIp st (st.ip+3)) .sp (st.regs .sp-2)) .ss (st.regs .sp-2) (st.ip+3))
    (st.ip+3+BitVec.ofNat 16 (target+65536-(site+3)))=nativeNearCallState st site target
  rw [destination,next]
  rfl

theorem native_nearCall_state_frame (st : State) (site target : Nat) :
    (nativeNearCallState st site target).ip=BitVec.ofNat 16 target ∧
    (nativeNearCallState st site target).regs .sp=st.regs .sp-2 ∧
    (nativeNearCallState st site target).segments=st.segments ∧
    (nativeNearCallState st site target).flags=st.flags ∧
    (∀ register,register≠.sp → (nativeNearCallState st site target).regs register=st.regs register) ∧
    loadWord (nativeNearCallState st site target) .ss ((nativeNearCallState st site target).regs .sp)=BitVec.ofNat 16 (site+3) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro register different
    simp [nativeNearCallState,setIp,storeWord,setMemory,setReg,different]
  · change loadWord (storeWord (setReg (setIp st (BitVec.ofNat 16 (site+3))) .sp (st.regs .sp-2)) .ss (st.regs .sp-2) (BitVec.ofNat 16 (site+3))) .ss (st.regs .sp-2)=_
    exact stack_store_here _

theorem native_nearCall_target_cpu {image : Image} {st : State} {site target : Nat}
    (loaded : NativeSourceLiteralLoaded image st site ([0xe8]++relativeBytes target (site+3)))
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (bound : site+3≤65536) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (nativeNearCallState st site target) := by
  have cpu := native_nearCall_step loaded cs entry
  rw [native_nearCall_execute bound entry] at cpu
  exact cpu

end SlispCompiler.Correctness
