import SlispCompiler.Correctness.FullImageRetFreshEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshOpcodeEvents (machine : Machine) (opcode : Byte) : List PrefetchBus.Event :=
  [.bus (fullImageRetCodeBeat machine),.consumed true opcode]

/-- Read one actual opcode from a fresh queue, for either code alignment.
The high byte of an aligned refill keeps its RAM response provenance. -/
theorem fullImage_fresh_opcode_read (machine : Machine) (opcodeByte : Byte)
    (fresh : machine.prefetch.bytes = [])
    (actual : machine.arch.memory (fullImageRetCodeAddress machine) = opcodeByte)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshOpcodeEvents machine opcodeByte) [opcodeByte] (fullImageRetFreshConsumed machine) machine.arch.memory := by
  have low : BusAccess.lowByte (fullImageRetCodeWord machine) = opcodeByte :=
    (fullImageRam_read16_lowByte _ _).trans actual
  by_cases aligned : (PrefetchBus.target machine).aligned = true
  · let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory
      (fullImageRetCodeWord machine)
    have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
        [.readAlignedWord (PrefetchBus.target machine) (fullImageRetCodeWord machine)]
        fetched machine.arch.memory :=
      PrefetchBus.Fetch.word machine machine.arch.memory machine.arch.memory
        (fullImageRetCodeWord machine) owner aligned (by simp [fresh])
        (BusAccess.RamStep.readWord _ _)
    have consumed : Prefetch.consume fetched [BusAccess.highByte (fullImageRetCodeWord machine)] .firstByte =
        fullImageRetFreshConsumed machine := by
      simp [fetched,PrefetchBus.appendWord,Prefetch.consume,fullImageRetFreshConsumed,
        OperandBus.refresh,OperandBus.ramPlatform,fresh,aligned]
    rw [← consumed]
    simpa only [fullImageFreshOpcodeEvents,fullImageRetCodeBeat,aligned,ite_true,PrefetchBus.consumeOperation,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using
      (PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
        machine.arch.memory _ _ _ fetch
        (PrefetchBus.ReadBytes.consume true fetched _ _ _ opcodeByte [BusAccess.highByte (fullImageRetCodeWord machine)]
          [] [] (by simp [fetched,PrefetchBus.appendWord,fresh,low])
          (PrefetchBus.ReadBytes.done false _ _)))
  · have odd : (PrefetchBus.target machine).aligned = false := Bool.eq_false_iff.mpr aligned
    let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory opcodeByte
    have response : BusAccess.RamStep machine.arch.memory (.readByte (PrefetchBus.target machine) opcodeByte)
        machine.arch.memory := by
      have responseRead := BusAccess.RamStep.readByte machine.arch.memory (fullImageRetCodeAddress machine)
      rw [actual] at responseRead
      exact responseRead
    have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
        [.readByte (PrefetchBus.target machine) opcodeByte] fetched machine.arch.memory :=
      PrefetchBus.Fetch.initialOdd machine machine.arch.memory machine.arch.memory opcodeByte owner odd fresh response
    have consumed : Prefetch.consume fetched [] .firstByte = fullImageRetFreshConsumed machine := by
      simp [fetched,PrefetchBus.appendOddByte,Prefetch.consume,fullImageRetFreshConsumed,
        OperandBus.refresh,OperandBus.ramPlatform,fresh,odd]
    rw [← consumed]
    simpa only [fullImageFreshOpcodeEvents,fullImageRetCodeBeat,odd,ite_false,actual,PrefetchBus.consumeOperation,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,ite_true,Bool.false_eq_true] using
      (PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
        machine.arch.memory _ _ _ fetch
        (PrefetchBus.ReadBytes.consume true fetched _ _ _ opcodeByte [] [] []
          (by simp [fetched,PrefetchBus.appendOddByte,fresh]) (PrefetchBus.ReadBytes.done false _ _)))

end SlispCompiler.Correctness
