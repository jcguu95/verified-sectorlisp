import SlispCompiler.Correctness.FullImageInternIncAction
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Consume actual retained45 or a fresh RAM refill, without a queue reset.
Aided by Muse Spark and Codex. -/
def fullImageInternIncConsumed (queued : Bool) (machine : Machine) : Machine :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageRetFreshConsumed machine
def fullImageInternIncEvents (queued : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if queued then [.consumed true 0x45] else fullImageFreshOpcodeEvents machine 0x45
theorem fullImage_intern_inc_read (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0x45] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0x45)
    (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternIncEvents queued machine) [0x45] (fullImageInternIncConsumed queued machine) machine.arch.memory := by
  cases queued
  · simp only [Bool.false_eq_true,ite_false] at queue ⊢
    exact fullImage_fresh_opcode_read machine 0x45 queue (opcode rfl) owner
  · simp only [ite_true] at queue
    simpa only [fullImageInternIncEvents,fullImageInternIncConsumed,ite_true,List.cons_append,List.nil_append] using
      (PrefetchBus.ReadBytes.consume true machine (Prefetch.consume machine [] .firstByte) machine.arch.memory machine.arch.memory 0x45 [] [] [] queue
        (PrefetchBus.ReadBytes.done false _ _))
def fullImageInternIncParsed (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0x45] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0x45)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternIncConsumed queued machine) machine.arch.memory machine.arch.memory := {
  events:=fullImageInternIncEvents queued machine,bytes:=[0x45],decoded:=fullImageInternIncDecoded,
  actualParse:=rfl,exhausted:=rfl,read:=fullImage_intern_inc_read queued machine queue opcode owner }
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_read
