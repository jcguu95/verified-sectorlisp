import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- The real JE non-taken refill retains the high byte at189 and cursor190.
The compiler patch supplies E9; this is not an assumed queue oracle.
Aided by Muse Spark and Codex. -/
theorem fullImage_read_dispatch_intern_consumed_queue
    (machine : Machine) (fixed : machine.arch.segments .cs=0x2000)
    (opcode : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 189)=0xe9) :
    (fullImageShortBranchConsumed true machine 187).prefetch.bytes=[0xe9] ∧
      (fullImageShortBranchConsumed true machine 187).prefetch.nextOffset=190 := by
  have high := (fullImageCode_word_bytes machine 188 fixed (by decide)).2.trans opcode
  constructor
  · change [BusAccess.highByte (fullImageFreshTripleWord machine 188)]=[0xe9]
    exact congrArg (fun byte : Byte => [byte]) high
  · change (188 : Word)+2=190
    decide
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_dispatch_intern_consumed_queue
