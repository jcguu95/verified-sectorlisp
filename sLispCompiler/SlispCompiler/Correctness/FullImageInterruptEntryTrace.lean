import SlispCompiler.Correctness.FullImageInterruptEntryEvents

/- A constructed nine-event software-interrupt entry, without a trace oracle.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageInterruptEntry

def events (st : ArchitecturalState) (vector : Byte) (image : Word) : List RunControl.Event :=
  [.ordinary (.interrupt (.recognized (.internal vector))),
   .ordinary (.interrupt (.entryBeats (flagsBeats st image))),
   .ordinary (.interrupt (.entryBeats [])),
   .ordinary (.interrupt (.entryBeats (csBeats st vector image))),
   .ordinary (.interrupt (.entryBeats (vectorCSBeats st vector image))),
   .ordinary (.interrupt (.entryBeats (ipBeats st vector image))),
   .ordinary (.interrupt (.entryBeats (vectorIPBeats st vector image))),
   .ordinary (.interrupt .entryCompleted),.ordinary (.interrupt .handlerReady)]

theorem trace {before : InputControl.State Memory} {vector : Byte} {image : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (noReset : before.inputs.reset=false) (previousReset : before.previousReset=false)
    (boundary : before.phase=.boundary) (running : before.bus.machine.mode=.running)
    (owner : before.bus.machine.busOwner=.cpu) (platform : environment.platform=OperandBus.ramPlatform)
    (internal : before.bus.machine.pending.internal=some vector)
    (coherent : before.world=before.bus.machine.arch.memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noTrap : before.bus.machine.arch.flags.trap=false)
    (valid : FlagsImage.Encodes before.bus.machine.arch.flags image) :
    RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
      (events before.bus.machine.arch vector image) (.ordinary (atReady before vector image)) := by
  have canOperate : InputControl.CanOperate before := ⟨noReset,previousReset,by rw [running];decide⟩
  exact .next (recognized profiles haltProfile waitProfile canOperate boundary running internal coherent)
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (save_flags _ vector image valid))
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (disable_flags _ vector image))
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (save_cs _ vector image))
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (load_cs _ vector image))
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (save_ip _ vector image))
    (.next (entry_beats profiles haltProfile waitProfile noReset previousReset owner platform (load_ip _ vector image))
    (.next (finish profiles haltProfile waitProfile noReset previousReset)
    (.next (handler_ready profiles haltProfile waitProfile noReset previousReset noNmi noTrap) (.refl _)))))))))

theorem trace_length (st : ArchitecturalState) (vector : Byte) (image : Word) :
    (events st vector image).length=9 := rfl

theorem ready_frame (before : InputControl.State Memory) (vector : Byte) (image : Word) :
    (atReady before vector image).bus.machine.arch=(completed before.bus.machine.arch vector image).arch ∧
    (atReady before vector image).world=(atReady before vector image).bus.machine.arch.memory ∧
    (atReady before vector image).inputs=before.inputs ∧
    (atReady before vector image).phase=.boundary ∧
    (atReady before vector image).bus.machine.prefetch.bytes=[] ∧
    (atReady before vector image).bus.machine.prefetch.nextOffset=(atReady before vector image).bus.machine.arch.ip ∧
    (atReady before vector image).bus.machine.pending.internal=none ∧
    (atReady before vector image).bus.machine.pending.singleStep=false ∧
    (atReady before vector image).bus.machine.pending.nmi=before.bus.machine.pending.nmi ∧
    (atReady before vector image).bus.machine.arch.flags.trap=false ∧
    (atReady before vector image).bus.machine.arch.flags.interrupt=false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FullImageInterruptEntry
end SlispCompiler.Correctness
