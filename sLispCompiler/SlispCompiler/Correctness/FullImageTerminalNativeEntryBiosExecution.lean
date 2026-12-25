import SlispCompiler.Correctness.FullImageTerminalNativeEntry
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Execute the real BX/AX/CALL prologue using actual decoder certificates.
   Aided by Muse Spark and Codex. -/
theorem nativeEntry_runtime_three_steps {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip=BitVec.ofNat 16 image.entry) :
    RuntimeCore.Steps 3 machine (nativeEntryAfterCall image machine) := by
  have bx := nativeEntry_decode_window loaded cs 0 3 (by simpa using ip)
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes]) (nativeEntry_bx_decode image)
  have ax := nativeEntry_decode_window (nativeEntryBytesLoaded_afterBx loaded)
    (nativeEntryAfterBx_cs cs) 3 3 (nativeEntryAfterBx_ip ip)
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes]) (nativeEntry_ax_decode image)
  have call := nativeEntry_decode_window (nativeEntryBytesLoaded_afterAx loaded)
    (nativeEntryAfterAx_cs cs) 6 3 (nativeEntryAfterAx_ip ip)
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes]) (nativeEntry_call_decode image)
  exact .succ (fullImageCons_base_cpu bx) (.succ (fullImageCons_base_cpu ax)
    (.succ (fullImageCons_base_cpu call) (.zero _)))

theorem fullCompile_native_entry_bios_execution {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld) :
    SectorLisp.X86.BiosExecution 3 (loadBiosImage image) (nativeEntryAfterCall image (loadBiosImage image)) world world [] := by
  have loader := loaderCorrect text image compiled
  have loaded := fullCompile_nativeEntryLoaded compiled loader.2.2.2.2.2.2.1
  exact bios_execution_base_steps (nativeEntry_runtime_three_steps loaded loader.2.1 loader.1) world

theorem fullCompile_native_entry_initial_representation {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {world : BiosWorld} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image)
    (initial : InitialImageRep image semantic (loadBiosImage image) world)
    (fields : semantic.eval.atomicFields=nilAtomicFields)
    (spare : ReaderSpareBytes (loadBiosImage image) semantic.finish limit)
    (floor : 512+(reserve+2)≤32768) (suffix : limit+1+(reserve+2)≤32768) :
    FullImageEvalEntry image semantic (nativeEntryAfterCall image (loadBiosImage image)) limit reserve ∧
    SectorLisp.X86.BiosExecution 3 (loadBiosImage image) (nativeEntryAfterCall image (loadBiosImage image)) world world [] := by
  exact ⟨fullCompile_fullImageEvalEntry_terminal compiled spare
    (fullCompile_initial_terminal_stack_room compiled fields floor suffix) initial rfl,
    fullCompile_native_entry_bios_execution compiled world⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeEntry_runtime_three_steps
#print axioms SlispCompiler.Correctness.fullCompile_native_entry_bios_execution
#print axioms SlispCompiler.Correctness.fullCompile_native_entry_initial_representation
