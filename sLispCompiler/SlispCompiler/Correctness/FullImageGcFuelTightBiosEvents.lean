/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcFreshFuelTightBiosEvents
import SlispCompiler.Correctness.FullImageGcStoppedFuelTightBiosEvents
import SlispCompiler.Correctness.FullImageGcFuelTightBiosInterface
import SlispCompiler.Correctness.FullImageGcFuelBiosEventInduction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Every exact source-copy fuel constructs a legal full-image GC event run
with its complete source/architecture owned post. Fresh parents allocate one cell, so child end frontiers satisfy the old strong bound. Both child histories and
the actual finish are constructed, and the predecessor hypothesis is closed
using the existing strict child-fuel induction. No successful machine history is assumed. -/
theorem fullImageGcFuelMachineTightBiosEventRefines {text : String} {image : Image}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image) :
    FullImageGcFuelMachineTightBiosEventRefines image environment profiles haltProfile waitProfile biosWorld := by
  intro fuel
  cases fuel with
  | zero =>
    intro src h mark base next root result before returnIp sourceChildren closed copyRun agree
      entry bx si direction stackBudget heapRoom staticBound platform quiet
    simp [copy] at copyRun
  | succ fuel =>
    intro src h mark base next root result before returnIp sourceChildren closed copyRun agree
      entry bx si direction stackBudget heapRoom staticBound platform quiet
    cases root with
    | atom symbol =>
      obtain ⟨final,events,post,bios,memory⟩ := entry.stopped_tight_fuel_bios_event_post biosWorld profiles haltProfile waitProfile compiled
        quiet.queue (quiet.cursor.trans entry.ip) quiet.owner platform quiet.world quiet.running quiet.noReset
        quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant
        quiet.noNmi quiet.noIntr quiet.noTrap trivial stackBudget copyRun heapRoom
      exact ⟨final,9,events,post,bios,fun p _ => congrFun memory p⟩
    | cell a =>
      by_cases old : a < mark
      · obtain ⟨final,events,post,bios,memory⟩ := entry.stopped_tight_fuel_bios_event_post biosWorld profiles haltProfile waitProfile compiled
          quiet.queue (quiet.cursor.trans entry.ip) quiet.owner platform quiet.world quiet.running quiet.noReset
          quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant
          quiet.noNmi quiet.noIntr quiet.noTrap old stackBudget copyRun heapRoom
        exact ⟨final,9,events,post,bios,fun p _ => congrFun memory p⟩
      · cases source : src a with
        | none => simp [copy,old,source] at copyRun
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          exact fullImageGc_fresh_tight_fuel_owned_bios_event_from_run biosWorld profiles haltProfile waitProfile compiled old source copyRun
            sourceChildren closed agree entry bx si direction stackBudget heapRoom staticBound platform quiet
            (fullImageGcFuelMachineBiosEventRefines biosWorld profiles haltProfile waitProfile compiled fuel)

end SlispCompiler.Correctness
