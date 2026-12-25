import SlispCompiler.Correctness.FullImagePutCharReturnBiosEvents

/- Full echo register follows from actual AH/AL bytes, not only DL.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_print_echo_ax_word {st : ArchitecturalState}
    (high : SectorLisp.X86.readByteReg st .ah=14)
    (low : SectorLisp.X86.readByteReg st .al=40) : st.regs .ax=0x0e28 := by
  apply BitVec.eq_of_toNat_eq
  have highNat := congrArg BitVec.toNat high
  have lowNat := congrArg BitVec.toNat low
  have bound := (st.regs .ax).isLt
  change ((st.regs .ax).toNat/256)%256=14 at highNat
  have lowMod : (st.regs .ax).toNat%256=40 := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      Bool.false_eq_true,ite_false,Nat.div_one,BitVec.toNat_ofNat,show (40 : Byte).toNat=40 by decide] using lowNat
  change (st.regs .ax).toNat<65536 at bound
  change (st.regs .ax).toNat=3624

  omega

end SlispCompiler.Correctness
