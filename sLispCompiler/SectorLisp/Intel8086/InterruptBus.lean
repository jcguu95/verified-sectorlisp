import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.FlagsImage
import SectorLisp.Intel8086.InterruptControl

namespace SectorLisp.Intel8086
namespace InterruptBus

/-- Source-only candidate using the detailed ordering in Intel1979 printed
2-46: save FLAGS, clear IF/TF, save CS, read vector CS, save IP, read vector IP.
The abstract presentation in2-26/Figure2-29 is not used to commute memory
operations. RAM/IVT alias and device side effects are retained. -/
inductive Phase where
  | saveFlags | disableControl | saveCS | loadCS | saveIP | loadIP | completed
  deriving DecidableEq, Repr

def Phase.rank : Phase → Nat
  | .saveFlags => 0 | .disableControl => 1 | .saveCS => 2
  | .loadCS => 3 | .saveIP => 4 | .loadIP => 5 | .completed => 6

structure Context where
  vector : Byte
  returnOffset : Word
  originalCS : Word
  originalFlags : Flags

structure Frame (World : Type) where
  phase : Phase
  context : Context
  arch : ArchitecturalState
  world : World

/-- The controller supplies a recognized cause and the actual resume IP.
Context values are frozen from the entry state, not from a Lisp endpoint. -/
def start {World : Type} (before : ArchitecturalState) (world : World)
    (cause : InterruptControl.Cause) (returnOffset : Word) : Frame World :=
  let saved : Context :=
    { vector := cause.vector
      returnOffset := returnOffset
      originalCS := before.segments .cs
      originalFlags := before.flags }
  { phase := .saveFlags, context := saved, arch := before, world := world }

def stackAddress (arch : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (arch.segments .ss) (arch.regs .sp - 2)

def vectorAddress (context : Context) : Address := BitVec.ofNat 20 (4 * context.vector.toNat)

def afterPush {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (world : World) (next : Phase) : Frame World :=
  { frame with
    phase := next
    arch := OperandBus.refresh platform
      (SectorLisp.X86.setReg frame.arch .sp (frame.arch.regs .sp - 2)) world
    world := world }

def disableControl {World : Type} (frame : Frame World) : Frame World :=
  { frame with
    phase := .saveCS
    arch := { frame.arch with flags :=
      { frame.arch.flags with interrupt := false, trap := false } } }

def afterReadCS {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) : Frame World :=
  { frame with
    phase := .saveIP
    arch := OperandBus.refresh platform
      { frame.arch with segments := fun segment =>
          if segment = .cs then value else frame.arch.segments segment } world
    world := world }

def afterReadIP {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) : Frame World :=
  { frame with
    phase := .completed
    arch := OperandBus.refresh platform (SectorLisp.X86.setIp frame.arch value) world
    world := world }

inductive Step {World : Type} (platform : OperandBus.Platform World) :
    Frame World → List BusAccess.Beat → Frame World → Prop where
  | saveFlags (frame : Frame World) (image : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .saveFlags)
      (imageValid : FlagsImage.Encodes frame.context.originalFlags image)
      (response : BusAccess.WriteWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) image beats world) :
      Step platform frame beats (afterPush platform frame world .disableControl)
  | disableControl (frame : Frame World) (phase : frame.phase = .disableControl) :
      Step platform frame [] (disableControl frame)
  | saveCS (frame : Frame World) (world : World) (beats : List BusAccess.Beat)
      (phase : frame.phase = .saveCS)
      (response : BusAccess.WriteWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) frame.context.originalCS beats world) :
      Step platform frame beats (afterPush platform frame world .loadCS)
  | loadCS (frame : Frame World) (value : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .loadCS)
      (response : BusAccess.ReadWord platform.bus frame.world
        (.memory (vectorAddress frame.context + 2)) value beats world) :
      Step platform frame beats (afterReadCS platform frame value world)
  | saveIP (frame : Frame World) (world : World) (beats : List BusAccess.Beat)
      (phase : frame.phase = .saveIP)
      (response : BusAccess.WriteWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) frame.context.returnOffset beats world) :
      Step platform frame beats (afterPush platform frame world .loadIP)
  | loadIP (frame : Frame World) (value : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .loadIP)
      (response : BusAccess.ReadWord platform.bus frame.world
        (.memory (vectorAddress frame.context)) value beats world) :
      Step platform frame beats (afterReadIP platform frame value world)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    Frame World → List BusAccess.Beat → Frame World → Prop where
  | refl (frame : Frame World) : Steps platform frame [] frame
  | next {before middle after : Frame World} {head tail : List BusAccess.Beat} :
      Step platform before head middle → Steps platform middle tail after →
      Steps platform before (head ++ tail) after

def Entry {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (cause : InterruptControl.Cause)
    (returnOffset : Word) (beats : List BusAccess.Beat)
    (after : ArchitecturalState) (finalWorld : World) : Prop :=
  ∃ frame, Steps platform (start before world cause returnOffset) beats frame ∧
    frame.phase = .completed ∧ after = frame.arch ∧ finalWorld = frame.world

theorem start_flags {World : Type} (before : ArchitecturalState) (world : World)
    (cause : InterruptControl.Cause) (returnOffset : Word) :
    (start before world cause returnOffset).context.originalFlags = before.flags := rfl

theorem step_context {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (step : Step platform before beats after) : after.context = before.context := by
  cases step <;> rfl

theorem step_phase_advance {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (step : Step platform before beats after) : after.phase.rank = before.phase.rank + 1 := by
  cases step <;> simp_all [Phase.rank, afterPush, disableControl, afterReadCS, afterReadIP]

theorem steps_context {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (steps : Steps platform before beats after) : after.context = before.context := by
  induction steps with
  | refl frame => rfl
  | next head tail ih => exact ih.trans (step_context head)

end InterruptBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptBus.start_flags
#print axioms SectorLisp.Intel8086.InterruptBus.step_context
#print axioms SectorLisp.Intel8086.InterruptBus.step_phase_advance
#print axioms SectorLisp.Intel8086.InterruptBus.steps_context
