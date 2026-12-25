import SlispCompiler.Correctness.FullImageRead22NulCode
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original BP is a resource view; the actual NUL instruction uses DI/BH.
aided by Muse Spark and Codex. -/
theorem fullImage_read22_nul_bp_commute (before : ArchitecturalState) (cache : Word) :
    SectorLisp.X86.getTokenTerminate (SectorLisp.X86.setReg before .bp cache)=
      SectorLisp.X86.setReg (SectorLisp.X86.getTokenTerminate before) .bp cache := by
  simp [SectorLisp.X86.getTokenTerminate,SectorLisp.X86.getTokenSiteInstruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.byteMoveData,SectorLisp.X86.RuntimeCore.readByteSource,
    SectorLisp.X86.readByteLocation,SectorLisp.X86.writeByteLocation,SectorLisp.X86.effectiveOffset,
    SectorLisp.X86.setMemory,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh]

theorem fullImage_read22_nul_cache_view_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : ArchitecturalState} {limit reserve scratch : Nat}
    {token : List Byte} {cache cursor : Word} {world : SectorLisp.X86.BiosWorld}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before scratch token)
    (destination : before.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.regs .di).toNat) :
    FullImageExecutionPre image semantic (SectorLisp.X86.setReg (SectorLisp.X86.getTokenTerminate before) .bp cache) limit reserve ∧
    FullImageKeyboardEnvironment (SectorLisp.X86.getTokenTerminate before) world cursor ∧
    SectorLisp.X86.ScratchTokenRep (SectorLisp.X86.getTokenTerminate before) scratch token ∧
    (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord (SectorLisp.X86.getTokenTerminate before) .ss offset=
      SectorLisp.X86.loadWord before .ss offset) := by
  have ds : before.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have high : 32768≤(before.regs .di).toNat := by omega
  have resource := pre.token_terminate compiled (by simpa [SectorLisp.X86.setReg] using heapScratch)
  rw [fullImage_read22_nul_bp_commute] at resource
  have bx : before.regs .bx=2 := by simpa [SectorLisp.X86.setReg] using pre.bx
  have zero : SectorLisp.X86.readByteReg before .bh=0 := by
    change BitVec.ofNat 8 ((before.regs .bx).toNat/256)=0
    rw [bx];rfl
  refine ⟨resource,keyboard.token_terminate ds high,SectorLisp.X86.get_token_terminate_token tokenRep destination ds zero,?_⟩
  intro offset bound
  have word := fullImage_token_terminate_caller_word compiled pre
    (by simpa [SectorLisp.X86.setReg] using high) bound
  rw [fullImage_read22_nul_bp_commute] at word
  exact word
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_bp_commute
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_cache_view_resources
