import SlispCompiler.Correctness.FullImageInternScasAction
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Consume actual retainedAE or a fresh RAM refill, without a queue reset.
Aided by Muse Spark and Codex. -/
def fullImageInternScasConsumed (queued : Bool) (machine : Machine) : Machine :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageRetFreshConsumed machine
def fullImageInternScasEvents (queued : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if queued then [.consumed true 0xae] else fullImageFreshOpcodeEvents machine 0xae
theorem fullImage_intern_scas_read (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0xae] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0xae)
    (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternScasEvents queued machine) [0xae] (fullImageInternScasConsumed queued machine) machine.arch.memory := by
  cases queued
  · simp only [Bool.false_eq_true,ite_false] at queue ⊢
    exact fullImage_fresh_opcode_read machine 0xae queue (opcode rfl) owner
  · simp only [ite_true] at queue
    simpa only [fullImageInternScasEvents,fullImageInternScasConsumed,ite_true,List.cons_append,List.nil_append] using
      (PrefetchBus.ReadBytes.consume true machine (Prefetch.consume machine [] .firstByte) machine.arch.memory machine.arch.memory 0xae [] [] [] queue
        (PrefetchBus.ReadBytes.done false _ _))
def fullImageInternScasParsed (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0xae] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0xae)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternScasConsumed queued machine) machine.arch.memory machine.arch.memory := {
  events:=fullImageInternScasEvents queued machine,bytes:=[0xae],decoded:=fullImageInternScasDecoded,
  actualParse:=rfl,exhausted:=rfl,read:=fullImage_intern_scas_read queued machine queue opcode owner }
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_scas_read
