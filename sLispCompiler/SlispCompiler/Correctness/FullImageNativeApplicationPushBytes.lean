import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual compiled PUSH DX/CX/AX and MOVDI opcode, not a supplied window.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_push_bytes {text : String} {image : Image} {machine : SectorLisp.X86.State}
    {node site : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (code : CodeBytesLoaded image machine) (found : lookupLabel image.labels (1000+node)=.ok site)
    (cs : machine.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    site+58≤65536 ∧
    machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+37)))=0x52 ∧
    machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+38)))=0x51 ∧
    machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+39)))=0x50 ∧
    machine.memory (SectorLisp.X86.physical (machine.segments .cs) (BitVec.ofNat 16 (site+40)))=0xbf := by
  obtain ⟨bound,loaded,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond code found
  rw [cs]
  exact ⟨bound,by simpa using loaded 0 _ (by rfl),by simpa [Nat.add_assoc] using loaded 1 _ (by rfl),
    by simpa [Nat.add_assoc] using loaded 2 _ (by rfl),by simpa [Nat.add_assoc] using loaded 3 _ (by rfl)⟩
end SlispCompiler.Correctness
