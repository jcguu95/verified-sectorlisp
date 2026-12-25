import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- All input keys use an actual constructed queue/stub execution; FLAGS are
encoded locally rather than supplied as an extra environment witness.
Aided by Muse Spark and Codex. -/

/-- Uniform real label21 keyboard/echo return for every available key. The
initial RAM queue and IRET-only teletype stub suffice; both CR and non-CR
paths are constructed, with no successful machine history premise. -/
theorem fullCompile_getToken_keyboard_queue_echo_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    ∃ count returned requests,
      SectorLisp.X86.BiosExecution count before returned world
        {world with keys := remaining, teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 28 else 22) ∧
      returned.ip = BitVec.ofNat 16 (target+9) ∧ returned.regs .sp = before.regs .sp := by
  let imageFlags := encodeFlags (fullImageGetTokenKeyboardCleared before).flags
  have valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags imageFlags := flags_encode_decode _
  by_cases cr : key.ascii = BitVec.ofNat 8 13
  · obtain ⟨returned, first, second, run, firstCr, secondLf, ip, stack⟩ :=
      fullCompile_getToken_keyboard_queue_crlf_return compiled pre covered found entry valid loaded vector keys available teletype cr false
    refine ⟨28, returned, [first,second], ?_, ?_, by simp [cr], ip, stack⟩
    · simpa using run
    · simp [cr, firstCr, secondLf]
  · obtain ⟨returned, request, run, character, ip, stack⟩ :=
      fullCompile_getToken_keyboard_queue_nonCr_return compiled pre covered found entry valid loaded vector keys available teletype cr
    refine ⟨22, returned, [request], ?_, ?_, by simp [cr], ip, stack⟩
    · simpa using run
    · simp [cr, character]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_echo_return
