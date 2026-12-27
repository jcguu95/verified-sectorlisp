import SectorLispWasm.RepairedRawPreciseReadValue
import SectorLispWasm.RepairedPairedRead

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Every finite original parser cost on a paired reader constructs the real
native31 call and mapped return, retaining full paired output heap, exact names,
raw-record state, counters, memory growth and ordered I/O. The original partial
atomic map is untouched; the actual raw field view is derived by the decoder.
Host/scalar capacities remain explicit, with no target derivation or run given. -/
theorem paired_precise_read_value_correct (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader parsed : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (RepairedReader.readRawState reader) parsed value events cost)
    (actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) (paired : PairedReaderState reader actual sigma)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds actual.eval (SourceNames.ofReader actual)
      fuel steps pending hits s m dynamic)
    (limits : RepairedReader.ReadLimits env.toReadRuntime bounds)
    (heapSpace : parsed.eval.data.next≤env.heapLimit) (atomSpace : parsed.finish≤env.atomLimit)
    (queueBound : reader.eval.world.keys.length≤bounds.maxToken)
    (enough : cost≤fuel) (instanceEq : caller.inst=env.inst)
    (input : ScanInput w reader.eval.world.keys)
    (valid : ∀ key∈reader.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(events.filterMap biosOutput).length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+events.length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ actualFinal actions s' m' w' dynamic', PairedReaderState parsed actualFinal sigma ∧
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr sigma value))],w'⟩ ∧
      RawRecordEvaluationState env bounds actualFinal.eval
        (SourceNames.ofReader actualFinal) (fuel-cost)
        (steps+BitVec.ofNat 32 cost) (extendedByte actualFinal.pending) hits s' m' dynamic' ∧
      Encodable (mapPtr sigma value) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
      ScanInput w' actualFinal.eval.world.keys := by
  obtain ⟨target,targetCost,targetPair⟩:=paired_read_cost browserReaderContext source _ sigma paired.raw
  have targetHeap : target.eval.data.next≤env.heapLimit := by rw [←targetPair.heap.nextEq];exact heapSpace
  have targetAtoms : target.finish≤env.atomLimit := by rw [←targetPair.finish];exact atomSpace
  obtain ⟨actions,s',m',w',dynamic',run,final,encoded,growth,effects,inputFinal⟩:=
    RepairedReader.raw_precise_read_value_correct env bounds b targetCost fuel steps pending hits s m caller w dynamic state limits
      targetHeap targetAtoms (by simpa only [←paired.world] using queueBound)
      (by simpa only [←paired.world] using enough) instanceEq (by simpa only [←paired.world] using input)
      (by simpa only [←paired.world] using valid) noMutations
      (by simpa only [←paired.world] using outputRoom) (by simpa only [←paired.world] using eventRoom)
  let actualFinal : AssemblyReader.ReaderState :=
    {target with eval:={target.eval with atomicFields:=rawFields (recordByte target.records)}}
  have pairedFinal : PairedReaderState parsed actualFinal sigma :=
    ⟨targetPair.heap,targetPair.cache,targetPair.world,targetPair.records,targetPair.finish,targetPair.pending⟩
  exact ⟨actualFinal,actions,s',m',w',dynamic',pairedFinal,run,final,encoded,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_read_value_correct
