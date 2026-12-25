import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SectorLisp.X86.BiosExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxHeartbeats 1000000

/-- One actual near-CALL CPU step and exact RAM data action. This certificate
is not the interrupt/prefetch/retirement RunControl execution duty.
Aided by Muse Spark and Codex. -/
theorem native_nearCall_cpu_bios_ram (world : BiosWorld) (profiles : ExecutionData.Profiles)
    {image : Image} {st : SectorLisp.X86.State} {site target : Nat}
    (loaded : NativeSourceLiteralLoaded image st site ([0xe8]++relativeBytes target (site+3)))
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (bound : site+3≤65536) (entry : st.ip=BitVec.ofNat 16 site) :
    RuntimeCore.Step st (nativeNearCallState st site target) ∧
    ArchitectureCore.Step st (nativeNearCallState st site target) ∧
    SectorLisp.X86.BiosExecution 1 st (nativeNearCallState st site target) world world [] ∧
    (nativeNearCallState st site target).ip=BitVec.ofNat 16 target ∧
    (nativeNearCallState st site target).regs .sp=st.regs .sp-2 ∧
    loadWord (nativeNearCallState st site target) .ss ((nativeNearCallState st site target).regs .sp)=BitVec.ofNat 16 (site+3) ∧
    ExecutionData.Action OperandBus.ramPlatform profiles none 3
      (.callNear (.relative (BitVec.ofNat 16 (target+65536-(site+3)))))
      st st.memory (fullImageGcCallBeats st) (nativeNearCallState st site target) (fullImageGcCallWorld st) := by
  have cpu := native_nearCall_target_cpu loaded cs bound entry
  have frame := native_nearCall_state_frame st site target
  refine ⟨cpu,ArchitectureCore.base_step_lift cpu,bios_execution_base_steps (.succ cpu (.zero _)) world,
    frame.1,frame.2.1,frame.2.2.2.2.2,?_⟩
  have action := fullImageRam_nearCall_action profiles (BitVec.ofNat 16 (target+65536-(site+3))) st
  change ExecutionData.Action OperandBus.ramPlatform profiles none 3 _ st st.memory _
    (SectorLisp.X86.execute (.callRelative (BitVec.ofNat 16 (target+65536-(site+3)))) 3 st) _ at action
  rw [native_nearCall_execute bound entry] at action
  exact action

/-- Checked compiler CALL223 derives its actual native return word; no expected
callee stack word is an assumption. -/
theorem fullCompile_native_application_call223_cpu (world : BiosWorld) (profiles : ExecutionData.Profiles)
    {text : String} {image : Image} {st : SectorLisp.X86.State} {node site : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (site+43)) :
    RuntimeCore.Step st (nativeNearCallState st (site+43) 223) ∧
    ArchitectureCore.Step st (nativeNearCallState st (site+43) 223) ∧
    SectorLisp.X86.BiosExecution 1 st (nativeNearCallState st (site+43) 223) world world [] ∧
    (nativeNearCallState st (site+43) 223).ip=223 ∧
    (nativeNearCallState st (site+43) 223).regs .sp=st.regs .sp-2 ∧
    loadWord (nativeNearCallState st (site+43) 223) .ss ((nativeNearCallState st (site+43) 223).regs .sp)=BitVec.ofNat 16 (site+46) ∧
    ExecutionData.Action OperandBus.ramPlatform profiles none 3
      (.callNear (.relative (BitVec.ofNat 16 (223+65536-(site+46)))))
      st st.memory (fullImageGcCallBeats st) (nativeNearCallState st (site+43) 223) (fullImageGcCallWorld st) := by
  obtain ⟨bound,pushLiteral,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond code found
  have literal : NativeSourceLiteralLoaded image st (site+43) ([0xe8]++relativeBytes 223 ((site+43)+3)) := by
    simpa [Nat.add_assoc] using evlis
  simpa [Nat.add_assoc] using native_nearCall_cpu_bios_ram world profiles literal cs (by omega) entry

/-- Checked compiler CALL334 derives return site+55, discharging the pure
CALL-stack premise used by the following Apply-to-GC-entry theorem. Event
prefetch/retirement and the preceding application prefix remain open. -/
theorem fullCompile_native_application_call334_cpu (world : BiosWorld) (profiles : ExecutionData.Profiles)
    {text : String} {image : Image} {st : SectorLisp.X86.State} {node site : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (site+52)) :
    RuntimeCore.Step st (nativeNearCallState st (site+52) 334) ∧
    ArchitectureCore.Step st (nativeNearCallState st (site+52) 334) ∧
    SectorLisp.X86.BiosExecution 1 st (nativeNearCallState st (site+52) 334) world world [] ∧
    (nativeNearCallState st (site+52) 334).ip=334 ∧
    (nativeNearCallState st (site+52) 334).regs .sp=st.regs .sp-2 ∧
    loadWord (nativeNearCallState st (site+52) 334) .ss ((nativeNearCallState st (site+52) 334).regs .sp)=BitVec.ofNat 16 (site+55) ∧
    ExecutionData.Action OperandBus.ramPlatform profiles none 3
      (.callNear (.relative (BitVec.ofNat 16 (334+65536-(site+55)))))
      st st.memory (fullImageGcCallBeats st) (nativeNearCallState st (site+52) 334) (fullImageGcCallWorld st) := by
  obtain ⟨bound,pushLiteral,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond code found
  have literal : NativeSourceLiteralLoaded image st (site+52) ([0xe8]++relativeBytes 334 ((site+52)+3)) := by
    simpa [Nat.add_assoc] using applyCall
  simpa [Nat.add_assoc] using native_nearCall_cpu_bios_ram world profiles literal cs (by omega) entry

end SlispCompiler.Correctness
