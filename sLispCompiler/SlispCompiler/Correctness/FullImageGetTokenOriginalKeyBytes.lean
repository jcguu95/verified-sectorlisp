import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecisionSourceEvents
import SlispCompiler.Correctness.FullImageKeyboardSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Relate the actual BIOS key word and echo DX to the original reader's
   ASCII byte and exact keyRequests. Aided by Muse Spark and Codex. -/
theorem fullImage_getToken_key_word_byte (key : BiosKey) :
    BitVec.ofNat 8 key.word.toNat=key.ascii := by
  apply BitVec.eq_of_toNat_eq
  unfold BiosKey.word
  simp only [BitVec.toNat_ofNat]
  have ascii : key.ascii.toNat<256 := key.ascii.isLt
  have scan : key.scan.toNat<256 := key.scan.isLt
  have whole : key.ascii.toNat+256*key.scan.toNat<65536 := by omega
  rw [Nat.mod_eq_of_lt whole]
  omega

theorem fullImage_getToken_key_request_byte (machine : State) (key : BiosKey) :
    BitVec.ofNat 8 ((putCharRequestState (setReg machine .ax key.word)).regs .ax).toNat=key.ascii := by
  have paired := readByteReg_write_paired (setReg machine .ax key.word) .ah (BitVec.ofNat 8 14)
  change readByteReg (putCharRequestState (setReg machine .ax key.word)) .al=
    readByteReg (setReg machine .ax key.word) .al at paired
  have request : readByteReg (putCharRequestState (setReg machine .ax key.word)) .al=key.ascii := by
    refine paired.trans ?_
    simpa only [readByteReg,byteRegWord,byteRegHigh,setReg_same,Bool.false_eq_true,↓reduceIte,Nat.div_one]
      using fullImage_getToken_key_word_byte key
  simpa only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] using request

theorem fullImage_getToken_key_echo_byte (machine : State) (key : BiosKey) :
    BitVec.ofNat 8 ((if BitVec.ofNat 8 key.word.toNat=BitVec.ofNat 8 13 then (0x0e0a : Word) else
      (putCharRequestState (setReg machine .ax key.word)).regs .ax).toNat)=normalizeEchoByte key.ascii := by
  rw [fullImage_getToken_key_word_byte]
  by_cases cr : key.ascii=BitVec.ofNat 8 13
  · simpa only [cr,ite_true,normalizeEchoByte] using
      (show BitVec.ofNat 8 ((0x0e0a : Word).toNat)=BitVec.ofNat 8 10 from rfl)
  · simpa only [normalizeEchoByte,cr,ite_false] using fullImage_getToken_key_request_byte machine key

theorem FullImageExecutionPre.getToken_key_requests
    {image : Image} {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic machine limit reserve) (key : BiosKey) :
    AssemblyPrinter.characterRequests (fullImagePrintContext machine) (BitVec.ofNat 8 key.word.toNat)=
      AssemblyReader.keyRequests fullImageReaderContext key := by
  have context := pre.reader_context
  unfold fullImagePrintContext
  rw [context.1,context.2,fullImage_getToken_key_word_byte]
  by_cases cr : key.ascii=BitVec.ofNat 8 13 <;>
    simp [AssemblyPrinter.characterRequests,AssemblyReader.keyRequests,cr]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_key_word_byte
#print axioms SlispCompiler.Correctness.fullImage_getToken_key_request_byte
#print axioms SlispCompiler.Correctness.fullImage_getToken_key_echo_byte
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.getToken_key_requests
