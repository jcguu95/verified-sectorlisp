import SlispCompiler.Correctness.FullImagePutCharTeletypeBios
import SlispCompiler.Correctness.FullImageScratchExecutionFrame
import SlispCompiler.Correctness.FullImageEchoMachineFrame
/- Genuine PutChar resources independent of the changing DX role.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_teletype_stub_bios_cache_view
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {limit reserve : Nat} {cache : Word}
    (world : BiosWorld) (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (setReg st .bp cache) limit reserve)
    (loaded : FullImageTeletypeStubLoaded st)
    (entry : st.ip=151) (function : readByteReg st .ah=14) (covered : 6≤reserve) :
    ArchitectureCore.Steps 2 st (fullImageTeletypeReturned st) ∧
    SectorLisp.X86.BiosExecution 2 st (fullImageTeletypeReturned st) world
      {world with teletype:=world.teletype++[teletypeRequest st]} [.teletype (teletypeRequest st)] ∧
    (fullImageTeletypeReturned st).ip=153 ∧ (fullImageTeletypeReturned st).regs=st.regs ∧
    (fullImageTeletypeReturned st).segments=st.segments ∧ (fullImageTeletypeReturned st).flags=st.flags ∧
    FullImageExecutionPre image semantic (setReg (fullImageTeletypeReturned st) .bp cache) limit reserve ∧
    FullImageScratchFrame st (fullImageTeletypeReturned st) 6 ∧ FullImageTeletypeStubLoaded (fullImageTeletypeReturned st) ∧
    (∀ offset : Word,(st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (fullImageTeletypeReturned st) .ss offset=loadWord st .ss offset) := by
  have ss : st.segments .ss=0x7c0 := by change (setReg st .bp cache).segments .ss=0x7c0;rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have layout : InterruptLayout st := ⟨ss,by have lower : 512+reserve≤(st.regs .sp).toNat := pre.room.lower;omega,pre.room.upper⟩
  obtain ⟨witness,count,exited,request,after⟩ := fullImage_teletype_stub_witness world loaded layout function
  have decoded := fullCompile_put_char_interrupt_decode compiled pre.runtimeWrites pre.codeSegment entry
  have run := put_char_bios_call_execution layout entry witness.valid decoded witness.firmware witness.returned witness.service witness.abi
  have actual := run.2.2.1
  rw [count,exited,request,after] at actual
  have returnFrame := interrupt_iret_return layout 16 2 (flags_encode_decode st.flags)
  have registers : (fullImageTeletypeReturned st).regs=st.regs := by
    funext reg;by_cases stack : reg=.sp
    · subst reg;exact returnFrame.2.2.1
    · exact returnFrame.2.2.2.2.1 reg stack
  have segments : (fullImageTeletypeReturned st).segments=st.segments := by
    funext segment;by_cases code : segment=.cs
    · subst segment;exact returnFrame.2.1
    · exact returnFrame.2.2.2.2.2 segment code
  have flags : (fullImageTeletypeReturned st).flags=st.flags := returnFrame.2.2.2.1
  have scratch : FullImageScratchFrame st (fullImageTeletypeReturned st) 6 :=
    fullImage_interrupt_iret_scratch_frame layout 16 2 (flags_encode_decode st.flags)
  have view : FullImageScratchFrame (setReg st .bp cache) (setReg (fullImageTeletypeReturned st) .bp cache) 6 := by
    refine ⟨?_,rfl,?_,?_,scratch.segments,scratch.direction,scratch.bytes⟩
    · exact scratch.cx
    · exact scratch.sp
    · exact scratch.bx
  have common : FullImageExecutionPre image semantic (setReg (fullImageTeletypeReturned st) .bp cache) limit reserve :=
    fullImage_scratch_execution_frame compiled pre covered view
  have stubOut : FullImageTeletypeStubLoaded (fullImageTeletypeReturned st) :=
    (fullImage_teletype_stub_interrupt loaded layout 16 2 (encodeFlags st.flags)).memory_frame rfl
  have callers (offset : Word) (above : (st.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      loadWord (fullImageTeletypeReturned st) .ss offset=loadWord st .ss offset := by
    unfold loadWord read16
    rw [segments]
    have point : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
    have next : (physical (st.segments .ss) offset+1).toNat=31744+offset.toNat+1 :=
      (address_next_toNat (by rw [point];omega)).trans (by rw [point])
    rw [show (fullImageTeletypeReturned st).memory=(interruptData st 16 2 (encodeFlags st.flags)).memory from rfl,
      interrupt_byte_frame layout 16 2 (encodeFlags st.flags) (Or.inr (by rw [point];omega)),
      interrupt_byte_frame layout 16 2 (encodeFlags st.flags) (Or.inr (by rw [next];omega))]
  exact ⟨bios_execution_steps actual,actual,by unfold fullImageTeletypeReturned;rw [returnFrame.1,entry];rfl,
    registers,segments,flags,common,scratch,stubOut,callers⟩


end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_put_char_teletype_stub_bios_cache_view
