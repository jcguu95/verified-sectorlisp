import SectorLisp.X86.GetTokenProcedureCharacter

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Every low delimiter byte occurring in an empty-entry scanned token
forces that whole token to be its singleton. This includes ')'41 as well as
'('40 and preserves the actual binary's broader delimiter interval. -/
theorem scan_token_delimiter {pending delimiter : Byte} {keys : List BiosKey} {result : TokenScanResult}
    (bounded : delimiter.toNat≤41) (observed : scanToken pending [] keys=some result) :
    delimiter∈result.token ↔ result.token=[delimiter] := by
  constructor
  · intro member
    rcases scan_token_empty_lexeme observed with ⟨byte,single,_,_⟩ | ⟨_,names⟩
    · rw [single] at member
      have same : delimiter=byte := by simpa only [List.mem_singleton] using member
      simpa only [←same] using single
    · have impossible := names delimiter member
      omega
  · intro single
    simp only [single,List.mem_singleton]

/-- A caller-visible delimiter test is derived from the actual last-byte
fact, rather than supplied as a BIOS promise or chosen scanner result. -/
theorem get_token_reader_delimiter {pending delimiter : Byte} {keys : List BiosKey}
    {result : TokenScanResult} {out : State}
    (bounded : delimiter.toNat≤41) (observed : scanToken pending [] keys=some result)
    (saved : ∃ front, result.token=front++[readByteReg out .al]) :
    readByteReg out .al=delimiter ↔ result.token=[delimiter] := by
  obtain ⟨front,lastByte⟩ := saved
  have member : readByteReg out .al∈result.token := by
    rw [lastByte]
    exact List.mem_append.mpr (Or.inr (by simp only [List.mem_singleton]))
  constructor
  · intro same
    apply (scan_token_delimiter bounded observed).mp
    rw [←same]
    exact member
  · intro single
    rw [single] at member
    simpa only [List.mem_singleton] using member

/-- From the same actual86→118 scan and full return post, GetList's AL41
comparison agrees exactly with the singleton closing-parenthesis token.
No saved-SI/AL classification is a precondition. -/
theorem get_token_procedure_right_parenthesis {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (returned : GetTokenScanReturnPost semantic before stopped out after (32768+4*semantic.data.next) records finish result) :
    readByteReg out .al=41 ↔ result.token=[41] := by
  have saved := (get_token_procedure_character assumptions rep scan code entry room forward cs es ss lower upper
    fields tableSeparate run observed returned).1
  exact get_token_reader_delimiter (delimiter := 41) (by decide) observed saved

end SectorLisp.X86
#print axioms SectorLisp.X86.scan_token_delimiter
#print axioms SectorLisp.X86.get_token_reader_delimiter
#print axioms SectorLisp.X86.get_token_procedure_right_parenthesis
