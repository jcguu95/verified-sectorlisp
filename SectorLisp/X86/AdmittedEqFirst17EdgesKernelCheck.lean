import SectorLisp.X86.BinaryBuiltinEntry
import SectorLisp.X86.BuiltinHeader
import SectorLisp.X86.ContextualFirmwareKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft

open ContextualFirmwareDesignDraft

/- SOURCE ONLY: these intrinsic frames do not assert decoding, a completed run,
   or a first return. The caller combines them with the public site certificates. -/
def EqReadonlySpFrame (before out : State) : Prop :=
  out.memory = before.memory ∧ out.segments = before.segments ∧
  out.regs .sp = before.regs .sp

inductive EqPrefixReadSite where
  | limit | resolve | first | atomBranch
  | printCompare | printBranch | readCompare | readBranch
  | carCompare | carBranch | consCompare | cdrBranch
  | tail | second | consBranch

def eqPrefixBuiltinSite : EqPrefixReadSite → BuiltinSite
  | .limit => .limit
  | .resolve => .resolve
  | .first => .first
  | .atomBranch => .atomBranch
  | .printCompare => .printCompare
  | .printBranch => .printBranch
  | .readCompare => .readCompare
  | .readBranch => .readBranch
  | .carCompare => .carCompare
  | .carBranch => .carBranch
  | .consCompare => .consCompare
  | .cdrBranch => .cdrBranch
  | .tail => .tail
  | .second => .second
  | .consBranch => .consBranch

/-- Each of the fifteen actual builtin edges preserves RAM, segments and SP.
No hypothesis about the output machine, heap, decoded bytes or flags is needed. -/
theorem eq_prefix_site_frame (site : EqPrefixReadSite) (auxiliary : Bool) (st : State) :
    EqReadonlySpFrame st (RuntimeCore.execute auxiliary
      (builtinSiteInstruction (eqPrefixBuiltinSite site))
      (builtinSiteLength (eqPrefixBuiltinSite site)) st) := by
  have memoryFrame := builtin_site_memory_frame (eqPrefixBuiltinSite site) auxiliary st
  refine ⟨memoryFrame.1,memoryFrame.2,?_⟩
  cases site <;> simp [eqPrefixBuiltinSite,builtinSiteInstruction,builtinSiteLength,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
    writeOperand,setReg,setIp,setFlags,byteAluData,lodswData] <;> split <;> rfl

/-- First actual edge: TEST334 retains every register, including SP, for any AF. -/
theorem eq_apply_test_frame (auxiliary : Bool) (st : State) :
    EqReadonlySpFrame st (applyTest auxiliary st) := by
  have frame := eval_atom_test_frame auxiliary st
  exact ⟨frame.memory,frame.segments,congrFun frame.registers .sp⟩

/-- Second actual edge: JNS336 is framed relative to its actual TEST input. -/
theorem eq_apply_branch_frame (auxiliary : Bool) (st : State) :
    EqReadonlySpFrame (applyTest auxiliary st) (applyDispatch auxiliary st) := by
  have first := eq_apply_test_frame auxiliary st
  have total := apply_dispatch_frame auxiliary st
  exact ⟨total.memory.trans first.1.symm,
    total.segments.trans first.2.1.symm,
    (congrFun total.registers .sp).trans first.2.2.symm⟩

/-- RAM equality supplies the actual outside-write obligation at each edge. -/
theorem eq_readonly_sp_outside {before out : State} (frame : EqReadonlySpFrame before out) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  exact congrFun frame.1 point

/-- The same edge frame transports the fixed runtime image without new bounds. -/
theorem eq_readonly_sp_code {before out : State} (loaded : RuntimeCodeLoaded before)
    (frame : EqReadonlySpFrame before out) : RuntimeCodeLoaded out := by
  intro i bounded
  simpa only [frame.1,frame.2.1] using loaded i bounded

/-- A convenient total frame for the explicit 2+4+8+3 endpoint; the fifteen
site frames above remain available separately for every intermediate guard. -/
theorem eq_prefix17_endpoint_frame (auxiliary : Bool) (st : State) :
    EqReadonlySpFrame st
      (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch auxiliary st))) := by
  have dispatch := apply_dispatch_frame auxiliary st
  have header := builtin_header_frame (applyDispatch auxiliary st)
  have binary := binary_builtin_frame (builtinHeader4 (applyDispatch auxiliary st))
  have arguments := binary_arguments_frame
    (cdrBranch8 (builtinHeader4 (applyDispatch auxiliary st)))
  refine ⟨?_,?_,?_⟩
  · exact arguments.memory.trans (binary.memory.trans (header.memory.trans dispatch.memory))
  · exact arguments.segments.trans (binary.segments.trans (header.segments.trans dispatch.segments))
  · exact (arguments.registers .sp (by decide) (by decide)).trans
      ((congrFun binary.registers .sp).trans
        ((header.registers .sp (by decide)).trans (congrFun dispatch.registers .sp)))

end SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_prefix_site_frame
#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_apply_test_frame
#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_apply_branch_frame
#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_readonly_sp_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_readonly_sp_code
#print axioms SectorLisp.X86.FirmwareAdmittedEqPrefixFrameDraft.eq_prefix17_endpoint_frame
