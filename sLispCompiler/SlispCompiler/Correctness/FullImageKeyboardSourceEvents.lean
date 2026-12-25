import SlispCompiler.Correctness.FullImageKeyboardEchoRequests
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Match one actual keyboard/echo execution to the complete source events.
   Aided by Muse Spark and Codex. -/
def fullImageReaderContext : AssemblyReader.ReaderContext := ⟨0,2⟩

theorem FullImageExecutionPre.reader_context {image : Image} {semantic : RuntimeEvalState}
    {machine : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic machine limit reserve) :
    readByteReg machine .bh=fullImageReaderContext.page ∧
      readByteReg machine .bl=fullImageReaderContext.color := by
  simp only [fullImageReaderContext,readByteReg,byteRegWord,byteRegHigh,pre.bx]
  constructor <;> rfl

/-- Both paths are constructed from the original queue and IRET-only stub.
The full source sequence includes the keyboard event before its exact echo
requests, including the CR then LF pair and both page/color bytes. -/
theorem fullCompile_getToken_keyboard_queue_source_events {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    ∃ returned count,
      SectorLisp.X86.BiosExecution count before returned world
        {world with keys := remaining, teletype := world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}
        (AssemblyReader.keyEvents fullImageReaderContext key) ∧
      returned.ip=BitVec.ofNat 16 (target+9) ∧ returned.regs .sp=before.regs .sp ∧
      count=(if key.ascii=13 then 28 else 22) := by
  by_cases cr : key.ascii=13
  · obtain ⟨returned,first,second,run,_,_,ip,sp,firstEq,secondEq⟩ :=
      fullCompile_getToken_keyboard_queue_crlf_requests compiled pre covered found entry valid loaded vector keys available teletype cr false
    rw [firstEq,secondEq] at run
    refine ⟨returned,28,?_,ip,sp,by simp only [cr,ite_true]⟩
    have keyCr : key.ascii=BitVec.ofNat 8 13 := cr
    simp only [AssemblyReader.keyEvents,AssemblyReader.keyRequests,fullImageReaderContext]
    rw [ite_eq_left keyCr]
    simpa only [List.map_cons,List.map_nil,
      show BitVec.ofNat 8 13=(13 : Byte) from by decide,
      show BitVec.ofNat 8 10=(10 : Byte) from by decide] using run
  · obtain ⟨returned,request,run,_,ip,sp,requestEq⟩ :=
      fullCompile_getToken_keyboard_queue_nonCr_requests compiled pre covered found entry valid loaded vector keys available teletype cr
    rw [requestEq] at run
    refine ⟨returned,22,?_,ip,sp,by simp only [ite_eq_right cr]⟩
    have keyNotCr : key.ascii≠BitVec.ofNat 8 13 := cr
    simpa only [AssemblyReader.keyEvents,AssemblyReader.keyRequests,fullImageReaderContext,
      ite_eq_right keyNotCr,List.map_cons,List.map_nil] using run

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.reader_context
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_source_events
