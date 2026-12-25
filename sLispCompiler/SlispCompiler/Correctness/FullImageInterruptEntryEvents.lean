import SlispCompiler.Correctness.FullImageInterruptEntryArchitecture
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual software-interrupt recognition and ordered entry lifecycle.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageInterruptEntry

def atFrame (before : InputControl.State Memory) (vector : Byte) (frame : InterruptBus.Frame Memory) : InputControl.State Memory :=
  InputControl.fromLifecycle before
    {machine:={InterruptLifecycle.consumeCause before.bus.machine (.internal vector) with arch:=frame.arch},
     world:=frame.world,inputs:=before.inputs,phase:=.entering (.internal vector) frame}

def atCompleted (before : InputControl.State Memory) (vector : Byte) (image : Word) : InputControl.State Memory :=
  let frame := completed before.bus.machine.arch vector image
  InputControl.fromLifecycle (atFrame before vector frame)
    (InterruptLifecycle.finishEntry (InputControl.toLifecycle (atFrame before vector frame) (.entering (.internal vector) frame)) (.internal vector) frame)

def atReady (before : InputControl.State Memory) (vector : Byte) (image : Word) : InputControl.State Memory :=
  let state := atCompleted before vector image
  InputControl.fromLifecycle state
    (InterruptLifecycle.ready (InputControl.toLifecycle state (.beforeHandler (.internal vector) before.bus.machine.arch.flags.trap)))

theorem recognized {before : InputControl.State Memory} {vector : Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (canOperate : InputControl.CanOperate before) (boundary : before.phase=.boundary)
    (running : before.bus.machine.mode=.running)
    (internal : before.bus.machine.pending.internal=some vector)
    (coherent : before.world=before.bus.machine.arch.memory) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.interrupt (.recognized (.internal vector))))
      (.ordinary (atFrame before vector (initial before.bus.machine.arch vector))) := by
  have decision := InterruptControl.internal_priority before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr vector internal
  have entry := InterruptLifecycle.Step.recognized (environment:=environment) (InputControl.toLifecycle before .boundary) (.internal vector) rfl running canOperate.1 decision
  have run := InputControl.Step.interruptBoundary (profiles:=profiles) (haltProfile:=haltProfile) (waitProfile:=waitProfile)
    before (.recognized (.internal vector)) _ canOperate boundary entry (by intro contradiction;cases contradiction)
  have same : InputControl.fromLifecycle before
      (InterruptLifecycle.beginCause (InputControl.toLifecycle before .boundary) (.internal vector) before.bus.machine.arch.ip)=
      atFrame before vector (initial before.bus.machine.arch vector) := by
    simp only [atFrame,initial,InterruptLifecycle.beginCause,InputControl.fromLifecycle,InputControl.toLifecycle,InterruptLifecycle.consumeCause,InterruptBus.start,coherent]
  have normalized : InputControl.Step environment profiles haltProfile waitProfile before
      (.interrupt (.recognized (.internal vector)))
      (InputControl.fromLifecycle before (InterruptLifecycle.beginCause (InputControl.toLifecycle before .boundary) (.internal vector) before.bus.machine.arch.ip)) := run
  rw [same] at normalized
  exact .ordinary _ _ _ normalized

theorem entry_beats {before : InputControl.State Memory} {vector : Byte}
    {first last : InterruptBus.Frame Memory} {beats : List BusAccess.Beat}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (noReset : before.inputs.reset=false) (previousReset : before.previousReset=false)
    (owner : before.bus.machine.busOwner=.cpu) (platform : environment.platform=OperandBus.ramPlatform)
    (step : InterruptBus.Step OperandBus.ramPlatform first beats last) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary (atFrame before vector first))
      (.ordinary (.interrupt (.entryBeats beats))) (.ordinary (atFrame before vector last)) := by
  let current := atFrame before vector first
  have canOperate : InputControl.CanOperate current := ⟨noReset,previousReset,by change ExecutionMode.running≠.resetHeld;intro contradiction;cases contradiction⟩
  have access : InterruptLifecycle.CanUseBeats current.bus.machine beats := Or.inr owner
  have execution := InterruptLifecycle.Step.entryBeats (environment:=environment)
    (InputControl.toLifecycle current (.entering (.internal vector) first)) (.internal vector) first last beats rfl noReset access (by rw [platform];exact step)
  exact .ordinary _ _ _ (InputControl.Step.interruptProgress current (.entering (.internal vector) first) (.entryBeats beats) _ canOperate rfl execution (by intro contradiction;cases contradiction))

theorem finish {before : InputControl.State Memory} {vector : Byte} {image : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (noReset : before.inputs.reset=false) (previousReset : before.previousReset=false) :
    RunControl.Step environment profiles haltProfile waitProfile
      (.ordinary (atFrame before vector (completed before.bus.machine.arch vector image)))
      (.ordinary (.interrupt .entryCompleted)) (.ordinary (atCompleted before vector image)) := by
  let frame := completed before.bus.machine.arch vector image
  let current := atFrame before vector frame
  have canOperate : InputControl.CanOperate current := ⟨noReset,previousReset,by change ExecutionMode.running≠.resetHeld;intro contradiction;cases contradiction⟩
  have execution := InterruptLifecycle.Step.entryCompleted (environment:=environment)
    (InputControl.toLifecycle current (.entering (.internal vector) frame)) (.internal vector) frame rfl noReset rfl
  exact .ordinary _ _ _ (InputControl.Step.interruptProgress current (.entering (.internal vector) frame) .entryCompleted _ canOperate rfl execution (by intro contradiction;cases contradiction))

theorem handler_ready {before : InputControl.State Memory} {vector : Byte} {image : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (noReset : before.inputs.reset=false) (previousReset : before.previousReset=false)
    (noNmi : before.bus.machine.pending.nmi=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary (atCompleted before vector image))
      (.ordinary (.interrupt .handlerReady)) (.ordinary (atReady before vector image)) := by
  let current := atCompleted before vector image
  have canOperate : InputControl.CanOperate current := ⟨noReset,previousReset,by change ExecutionMode.running≠.resetHeld;intro contradiction;cases contradiction⟩
  have phase : current.phase=.interrupt (.beforeHandler (.internal vector) before.bus.machine.arch.flags.trap) := rfl
  have decision : InterruptLifecycle.checkpoint (.internal vector) before.bus.machine.arch.flags.trap current.bus.machine.pending.nmi=.executeNext := by
    change InterruptControl.afterNonTrapEntry before.bus.machine.arch.flags.trap before.bus.machine.pending.nmi=.executeNext
    rw [noTrap,noNmi];rfl
  have execution := InterruptLifecycle.Step.handlerReady (environment:=environment)
    (InputControl.toLifecycle current (.beforeHandler (.internal vector) before.bus.machine.arch.flags.trap)) (.internal vector) before.bus.machine.arch.flags.trap rfl noReset decision
  exact .ordinary _ _ _ (InputControl.Step.interruptProgress current (.beforeHandler (.internal vector) before.bus.machine.arch.flags.trap) .handlerReady _ canOperate phase execution (by intro contradiction;cases contradiction))

end FullImageInterruptEntry
end SlispCompiler.Correctness
