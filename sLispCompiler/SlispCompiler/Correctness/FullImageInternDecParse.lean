import SlispCompiler.Correctness.FullImageInternDecAction
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Consume actual retained4F or a fresh RAM refill, without a queue reset.
Aided by Muse Spark and Codex. -/
def fullImageInternDecConsumed (queued : Bool) (machine : Machine) : Machine :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageRetFreshConsumed machine
def fullImageInternDecEvents (queued : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if queued then [.consumed true 0x4f] else fullImageFreshOpcodeEvents machine 0x4f
theorem fullImage_intern_dec_read (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0x4f] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0x4f)
    (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternDecEvents queued machine) [0x4f] (fullImageInternDecConsumed queued machine) machine.arch.memory := by
  cases queued
  · simp only [Bool.false_eq_true,ite_false] at queue ⊢
    exact fullImage_fresh_opcode_read machine 0x4f queue (opcode rfl) owner
  · simp only [ite_true] at queue
    simpa only [fullImageInternDecEvents,fullImageInternDecConsumed,ite_true,List.cons_append,List.nil_append] using
      (PrefetchBus.ReadBytes.consume true machine (Prefetch.consume machine [] .firstByte) machine.arch.memory machine.arch.memory 0x4f [] [] [] queue
        (PrefetchBus.ReadBytes.done false _ _))
def fullImageInternDecParsed (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0x4f] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0x4f)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternDecConsumed queued machine) machine.arch.memory machine.arch.memory := {
  events:=fullImageInternDecEvents queued machine,bytes:=[0x4f],decoded:=fullImageInternDecDecoded,
  actualParse:=rfl,exhausted:=rfl,read:=fullImage_intern_dec_read queued machine queue opcode owner }
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_read
