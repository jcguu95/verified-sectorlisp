import SectorLisp.X86.GetTokenProcedureReturnLowerFrame
import SectorLisp.X86.InternProcedure
import SectorLisp.X86.GetTokenScanFinish

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Initial append resources also reserve the future empty byte below the
complete scanner BIOS save area. Intern's later two-byte PUSH interval alone
would not justify preservation during the preceding keyboard/echo calls. -/
structure GetTokenAppendResources (semantic : AssemblyLisp.EvalState) (before : State)
    (scratch finish : Nat) (token : List Byte) : Prop where
  intern : InternAppendResources semantic before scratch finish token
  biosSeparate : finish+token.length+1<(before.regs .sp).toNat-8

/-- Transport purely initial append resources through a complete scanner
byte frame and actual return contract. The updated cache does not alter
atomic fields; the next empty byte is derived from initial RAM. -/
theorem get_token_append_resources_frame {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {after : BiosWorld} {scratch finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (resources : GetTokenAppendResources semantic before scratch finish result.token)
    (post : GetTokenScanReturnPost semantic before stopped out after scratch records finish result)
    (ds : before.segments .ds=0x7c0) (upper : (before.regs .sp).toNat+1<32768)
    (frame : ∀ point : Address, TokenLowerProtected before point → out.memory point=before.memory point) :
    InternAppendResources (keyboardEchoState semantic result.cache) out scratch finish result.token := by
  have stackNat : (out.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [post.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  refine ⟨resources.intern.sourceEnd,resources.intern.destinationEnd,resources.intern.codeSeparate,
    resources.intern.tokenSeparate,?_,resources.intern.fields,?_⟩
  · rw [stackNat]
    have separate := resources.biosSeparate
    omega
  · rw [post.segments]
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 (finish+result.token.length+1))).toNat=
        31744+finish+result.token.length+1 := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bound := resources.intern.destinationEnd
      omega
    have protection : TokenLowerProtected before
        (physical (before.segments .ds) (BitVec.ofNat 16 (finish+result.token.length+1))) := by
      refine ⟨?_,?_,?_⟩
      · rw [point]
        omega
      · rw [point]
        have bound := resources.intern.destinationEnd
        omega
      · rw [point]
        have separate := resources.biosSeparate
        omega
    exact (frame _ protection).trans resources.intern.empty

/-- The complete arbitrary admitted86 first-stop execution and actual
suffix derive the frame needed to transport initial append resources.
Neither final RAM zero nor a successful semantic scanner is assumed. -/
theorem get_token_procedure_append_resources {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped out)
    (post : GetTokenScanReturnPost semantic before stopped out after
      (32768+4*semantic.data.next) records finish result)
    (resources : GetTokenAppendResources semantic before (32768+4*semantic.data.next) finish result.token) :
    InternAppendResources (keyboardEchoState semantic result.cache) out
      (32768+4*semantic.data.next) finish result.token := by
  apply get_token_append_resources_frame resources post rep.heap.ds upper
  intro point protection
  exact get_token_procedure_return_lower_frame assumptions rep scan code entry room forward cs es ss lower upper
    fields tableSeparate zero run suffixRun protection

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_append_resources_frame
#print axioms SectorLisp.X86.get_token_procedure_append_resources
