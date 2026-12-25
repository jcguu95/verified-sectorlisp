import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageTeletypeStubExecution
import SlispCompiler.Correctness.FullImageInterruptScratchResources

/- Actual full-image INT151 and the independently constructed test IRET service.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageTeletypeReturned (st : State) : State := iretData (interruptData st 16 2 (encodeFlags st.flags))

theorem fullCompile_put_char_interrupt_decode {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=151) :
    ArchitectureCore.decode (fetch st)=some (.interrupt 16,2) := by
  have window := fullCompile_print_body_originalWindow (offset:=151) (length:=2) compiled loaded (Or.inl ⟨by decide,by decide⟩)
  have fetched := fetch_runtimeOriginalWindow_prefix window cs entry (by decide) (by rw [Binary.size];decide)
  have certificate : ∀ suffix : List Nat,ArchitectureCore.decode ((List.range 2).map (fun i => binaryByte (151+i))++suffix)=some (.interrupt 16,2) := by
    intro suffix;cases suffix <;> rfl
  have decoded := certificate ((fetch st).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  exact decoded

theorem fullCompile_put_char_teletype_stub_bios
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {limit reserve : Nat} {localEnvironment : Ptr}
    (world : BiosWorld) (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (data : DataBytesLoaded image st) (loaded : FullImageTeletypeStubLoaded st)
    (entry : st.ip=151) (function : readByteReg st .ah=14) (floor : 3590≤reserve) :
    ArchitectureCore.Steps 2 st (fullImageTeletypeReturned st) ∧
    SectorLisp.X86.BiosExecution 2 st (fullImageTeletypeReturned st) world
      {world with teletype:=world.teletype++[teletypeRequest st]} [.teletype (teletypeRequest st)] ∧
    (fullImageTeletypeReturned st).ip=153 ∧ (fullImageTeletypeReturned st).regs=st.regs ∧
    (fullImageTeletypeReturned st).segments=st.segments ∧ (fullImageTeletypeReturned st).flags=st.flags ∧
    FullImageCallPre image semantic (fullImageTeletypeReturned st) limit reserve localEnvironment ∧
    DataBytesLoaded image (fullImageTeletypeReturned st) ∧ FullImageTeletypeStubLoaded (fullImageTeletypeReturned st) ∧
    (∀ offset : Word,(st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (fullImageTeletypeReturned st) .ss offset=loadWord st .ss offset) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have layout : InterruptLayout st := ⟨ss,by have := pre.room.lower;omega,pre.room.upper⟩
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
  let savedFlags := storeWord st .ss (st.regs .sp-BitVec.ofNat 16 2) (encodeFlags st.flags)
  let savedCS := storeWord savedFlags .ss (savedFlags.regs .sp-BitVec.ofNat 16 4) (st.segments .cs)
  let savedIP := storeWord savedCS .ss (savedCS.regs .sp-BitVec.ofNat 16 6) (st.ip+2)
  have common1 : FullImageCallPre image semantic savedFlags limit reserve localEnvironment := FullImageCallPre.interrupt_scratch_store compiled pre (by omega) _
  have common2 : FullImageCallPre image semantic savedCS limit reserve localEnvironment := FullImageCallPre.interrupt_scratch_store compiled common1 (by omega) _
  have common3 : FullImageCallPre image semantic savedIP limit reserve localEnvironment := FullImageCallPre.interrupt_scratch_store compiled common2 (by omega) _
  have data1 : DataBytesLoaded image savedFlags := fullImage_interrupt_scratch_data compiled pre data (by omega) (by omega) _
  have data2 : DataBytesLoaded image savedCS := fullImage_interrupt_scratch_data compiled common1 data1 (by omega) (by omega) _
  have data3 : DataBytesLoaded image savedIP := fullImage_interrupt_scratch_data compiled common2 data2 (by omega) (by omega) _
  have memory : (fullImageTeletypeReturned st).memory=savedIP.memory := rfl
  have common : FullImageCallPre image semantic (fullImageTeletypeReturned st) limit reserve localEnvironment :=
    common3.readonly_control memory segments registers (congrArg (fun f : Flags => f.direction) flags)
  have dataOut : DataBytesLoaded image (fullImageTeletypeReturned st) := by intro i byte member;rw [memory];exact data3 i byte member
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
    registers,segments,flags,common,dataOut,stubOut,callers⟩

end SlispCompiler.Correctness
