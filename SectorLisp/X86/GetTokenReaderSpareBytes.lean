import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.GetTokenProcedureEvents
import SectorLisp.X86.GetTokenProcedureReturnLowerFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Every byte in the original spare interval survives an arbitrary admitted
GetToken86 scan and its actual three-instruction suffix. The semantic scanner,
full return post and exact I/O are derived from that same run; only original
spare RAM and its separation from the full BIOS save area are added inputs. -/
theorem get_token_reader_spare_backward {reader : AssemblyReader.ReaderState}
    {before stopped out : State} {world after : BiosWorld} {count limit : Nat}
    {events : List BiosEvent}
    (spare : ReaderSpareBytes before reader.finish limit)
    (separate : limit<(before.regs .sp).toNat-8)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffix : ArchitectureCore.Steps 3 stopped out) :
    ∃ result : TokenScanResult, scanToken reader.pending [] reader.eval.world.keys=some result ∧
      ArchitectureCore.Steps (count+3) before out ∧ BiosExecution (count+3) before out world after events ∧
      GetTokenScanReturnPost reader.eval before stopped out after (32768+4*reader.eval.data.next)
        reader.records reader.finish result ∧
      AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) out after ∧
      events=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      0<result.token.length ∧ ReaderSpareBytes out reader.finish limit := by
  obtain ⟨result,observed,steps,bios,post,represented,trace,nonempty⟩ :=
    get_token_procedure_reader_backward assumptions rep code entry room forward cs es ss lower upper
      fields tableSeparate zero run suffix
  have preserved : ReaderSpareBytes out reader.finish limit := by
    refine ⟨spare.ordered,spare.bounded,?_⟩
    intro offset above below
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
      rw [rep.evaluation.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bound := spare.bounded
      omega
    have protection : TokenLowerProtected before
        (physical (before.segments .ds) (BitVec.ofNat 16 offset)) := by
      refine ⟨?_,?_,?_⟩ <;> rw [point] <;> omega
    have byte := get_token_procedure_return_lower_frame assumptions rep.evaluation rep.symbols code entry room
      forward cs es ss lower upper fields tableSeparate zero run suffix protection
    rw [post.segments]
    exact byte.trans (spare.bytes offset above below)
  exact ⟨result,observed,steps,bios,post,represented,trace,nonempty,preserved⟩

/-- Pure scanner success and finite independent firmware supply construct
one actual86 scan/return preserving the entire original spare interval. The
backward theorem checks the same witness, including all BIOS writes and the
actual suffix; no post-scan zero interval or returned machine state is assumed. -/
theorem get_token_reader_spare_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {limit : Nat}
    (spare : ReaderSpareBytes before reader.finish limit)
    (separate : limit<(before.regs .sp).toNat-8)
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) :
    ∃ (count : Nat) (stopped out : State) (after : BiosWorld),
      BiosExecutionUntil (fun state => state.ip=118) count before stopped world after
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      ArchitectureCore.Steps 3 stopped out ∧ ArchitectureCore.Steps (count+3) before out ∧
      BiosExecution (count+3) before out world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetTokenScanReturnPost reader.eval before stopped out after (32768+4*reader.eval.data.next)
        reader.records reader.finish result ∧
      AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) out after ∧
      ReaderSpareBytes out reader.finish limit := by
  obtain ⟨count,stopped,out,after,events,run,suffix,steps,bios,represented,trace⟩ :=
    get_token_procedure_reader_forward supply assumptions rep code entry room forward cs es ss lower upper
      fields tableSeparate zero observed
  obtain ⟨computed,computedScan,actualSteps,actualBios,post,actualRep,actualTrace,nonempty,preserved⟩ :=
    get_token_reader_spare_backward spare separate assumptions rep code entry room forward cs es ss lower upper
      fields tableSeparate zero run suffix
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  rw [trace] at run bios
  exact ⟨count,stopped,out,after,run,suffix,steps,bios,post,actualRep,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_reader_spare_backward
#print axioms SectorLisp.X86.get_token_reader_spare_forward
