import SlispCompiler.Correctness.FullImageNativeRamMovParse

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeRamMovAddress (kind : FullImageNativeRamMovKind) (st : ArchitecturalState) : Address :=
  operandAddress st none (fullImageNativeRamMovEA kind)
def fullImageNativeRamMovValue (kind : FullImageNativeRamMovKind) (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageNativeRamMovAddress kind st)
def fullImageNativeRamMovBeats (kind : FullImageNativeRamMovKind) (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageNativeRamMovAddress kind st)
def fullImageNativeRamMovArch (kind : FullImageNativeRamMovKind) (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .ax (fullImageNativeRamMovValue kind st)) 4

def fullImageNativeRamMovInstruction : FullImageNativeRamMovKind → SectorLisp.X86.RuntimeCore.Instruction
  | .sourceCar => .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .si,none,0,.ds⟩))))
  | .sourceCdr => .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .si,none,2,.ds⟩))))
  | .quoteBody => .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))

/-- Genuine RAM word read at the operand's original effective address followed
by AX write and four-byte IP advance. Both data-bus alignments are covered. -/
theorem fullImage_native_ram_mov_action (kind : FullImageNativeRamMovKind) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 (fullImageNativeRamMovDecoded kind).instruction st st.memory
      (fullImageNativeRamMovBeats kind st) (fullImageNativeRamMovArch kind st) st.memory := by
  let out := SectorLisp.X86.setReg st .ax (fullImageNativeRamMovValue kind st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageNativeRamMovEA kind) : Operand .word))
      (fullImageNativeRamMovValue kind st) st.memory (fullImageNativeRamMovBeats kind st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageNativeRamMovAddress kind st))
  simpa only [List.append_nil,fullImageNativeRamMovDecoded,fullImageNativeRamMovArch,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 4) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .ax) (.operand (.mem (fullImageNativeRamMovEA kind)))
      (fullImageNativeRamMovValue kind st) st.memory st.memory st.memory (fullImageNativeRamMovBeats kind st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister .ax (fullImageNativeRamMovValue kind st) st.memory))

theorem fullImage_native_ram_mov_arch (kind : FullImageNativeRamMovKind) (st : ArchitecturalState) :
    fullImageNativeRamMovArch kind st=SectorLisp.X86.RuntimeCore.execute false (fullImageNativeRamMovInstruction kind) 4 st := by
  cases kind <;> simp [fullImageNativeRamMovArch,fullImageNativeRamMovValue,fullImageNativeRamMovAddress,fullImageNativeRamMovEA,
    fullImageNativeRamMovInstruction,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
    SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.effectiveOffset,
    SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,operandAddress,effectiveOffset,EA16.defaultSegment]

end SlispCompiler.Correctness
