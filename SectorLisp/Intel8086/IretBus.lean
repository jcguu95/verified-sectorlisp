import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.FlagsImage

namespace SectorLisp.Intel8086
namespace IretBus

/-- Source-only candidate for Intel1979 printed2-47 and the POP operation.
Each IP,CS,FLAGS stack read consumes the current device world before the next
pop. Queue invalidation and restored IF/TF recognition belong to retirement.
The presentation order is explicit; it is not a silicon bus-order certificate. -/
inductive Phase where
  | loadIP | loadCS | loadFlags | completed
  deriving DecidableEq, Repr

def Phase.rank : Phase → Nat
  | .loadIP => 0 | .loadCS => 1 | .loadFlags => 2 | .completed => 3

structure Frame (World : Type) where
  phase : Phase
  arch : ArchitecturalState
  world : World

def start {World : Type} (before : ArchitecturalState) (world : World) : Frame World :=
  { phase := .loadIP, arch := before, world := world }

def stackAddress (arch : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (arch.segments .ss) (arch.regs .sp)

def advanceStack (arch : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.setReg arch .sp (arch.regs .sp + 2)

def afterReadIP {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) : Frame World :=
  { phase := .loadCS
    arch := OperandBus.refresh platform
      (SectorLisp.X86.setIp (advanceStack frame.arch) value) world
    world := world }

def afterReadCS {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) : Frame World :=
  let advanced := advanceStack frame.arch
  { phase := .loadFlags
    arch := OperandBus.refresh platform
      { advanced with segments := fun segment =>
          if segment = .cs then value else advanced.segments segment } world
    world := world }

def afterReadFlags {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (image : Word) (world : World) : Frame World :=
  { phase := .completed
    arch := OperandBus.refresh platform
      { advanceStack frame.arch with flags := FlagsImage.decode image } world
    world := world }

inductive Step {World : Type} (platform : OperandBus.Platform World) :
    Frame World → List BusAccess.Beat → Frame World → Prop where
  | loadIP (frame : Frame World) (value : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .loadIP)
      (response : BusAccess.ReadWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) value beats world) :
      Step platform frame beats (afterReadIP platform frame value world)
  | loadCS (frame : Frame World) (value : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .loadCS)
      (response : BusAccess.ReadWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) value beats world) :
      Step platform frame beats (afterReadCS platform frame value world)
  | loadFlags (frame : Frame World) (image : Word) (world : World)
      (beats : List BusAccess.Beat) (phase : frame.phase = .loadFlags)
      (response : BusAccess.ReadWord platform.bus frame.world
        (.memory (stackAddress frame.arch)) image beats world) :
      Step platform frame beats (afterReadFlags platform frame image world)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    Frame World → Nat → List BusAccess.Beat → Frame World → Prop where
  | refl (frame : Frame World) : Steps platform frame 0 [] frame
  | next {before middle after : Frame World} {count : Nat}
      {head tail : List BusAccess.Beat} :
      Step platform before head middle → Steps platform middle count tail after →
      Steps platform before (count + 1) (head ++ tail) after

def Return {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (beats : List BusAccess.Beat)
    (after : ArchitecturalState) (finalWorld : World) : Prop :=
  ∃ frame count, Steps platform (start before world) count beats frame ∧
    frame.phase = .completed ∧ after = frame.arch ∧ finalWorld = frame.world

def isRead : BusAccess.Beat → Bool
  | .readByte _ _ | .readAlignedWord _ _ => true
  | .writeByte _ _ | .writeAlignedWord _ _ => false

def ReadOnly (beats : List BusAccess.Beat) : Prop :=
  ∀ beat ∈ beats, isRead beat = true

theorem word_read_only {World : Type} {interface : BusAccess.Interface World}
    {before after : World} {target : BusAccess.Target} {value : Word}
    {beats : List BusAccess.Beat}
    (read : BusAccess.ReadWord interface before target value beats after) : ReadOnly beats := by
  cases read <;> simp [ReadOnly, isRead]

theorem step_read_only {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (step : Step platform before beats after) : ReadOnly beats := by
  cases step with
  | loadIP value world beats phase response => exact word_read_only response
  | loadCS value world beats phase response => exact word_read_only response
  | loadFlags image world beats phase response => exact word_read_only response

theorem steps_read_only {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {count : Nat} {beats : List BusAccess.Beat}
    (steps : Steps platform before count beats after) : ReadOnly beats := by
  induction steps with
  | refl frame => simp [ReadOnly]
  | next head tail ih =>
      intro beat member
      rcases List.mem_append.mp member with first | second
      · exact step_read_only head beat first
      · exact ih beat second

theorem step_phase_advance {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (step : Step platform before beats after) : after.phase.rank = before.phase.rank + 1 := by
  cases step <;> simp_all [Phase.rank, afterReadIP, afterReadCS, afterReadFlags]

theorem ip_pop_preserves_flags {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) :
    (afterReadIP platform frame value world).arch.flags = frame.arch.flags := rfl

theorem cs_pop_preserves_flags {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (value : Word) (world : World) :
    (afterReadCS platform frame value world).arch.flags = frame.arch.flags := rfl

theorem flags_pop_restores_image {World : Type} (platform : OperandBus.Platform World)
    (frame : Frame World) (image : Word) (world : World) :
    (afterReadFlags platform frame image world).arch.flags = FlagsImage.decode image := rfl

end IretBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.IretBus.word_read_only
#print axioms SectorLisp.Intel8086.IretBus.step_read_only
#print axioms SectorLisp.Intel8086.IretBus.steps_read_only
#print axioms SectorLisp.Intel8086.IretBus.step_phase_advance
#print axioms SectorLisp.Intel8086.IretBus.ip_pop_preserves_flags
#print axioms SectorLisp.Intel8086.IretBus.cs_pop_preserves_flags
#print axioms SectorLisp.Intel8086.IretBus.flags_pop_restores_image
