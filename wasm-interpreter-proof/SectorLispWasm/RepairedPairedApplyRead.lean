import SectorLispWasm.RepairedPairedRead
import SectorLispWasm.RepairedPairedPrimitives
import SectorLispWasm.RepairedRawApplyRead

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Original READ Apply constructs the actual tick/dispatch/argument fetch,
hit16, native31 with one pending reset and both caller returns. The complete
original parser cost is transported first, preserving mapped output heap/root,
names, raw machine state, counters, growth and ordered observations. Original
partial fields and host/scalar capacities remain explicit; no target parser or
future run is assumed. Full original metadata lifting is a separate duty. -/
theorem paired_apply_read_correct (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader parsed : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (RepairedReader.readRawState reader) parsed value events cost)
    (actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) (paired : PairedReaderState reader actual sigma)
    (arguments first tail environment : Ptr)
    (found : AssemblyLisp.fetch reader.eval arguments=some (first,tail))
    (included : PartialFieldLift.Included reader.eval (SourceNames.ofReader actual))
    (atoms : AtomFields reader.eval)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds actual.eval (SourceNames.ofReader actual)
      fuel steps pending hits s m dynamic)
    (limits : RepairedReader.ReadLimits env.toReadRuntime bounds)
    (heapSpace : parsed.eval.data.next≤env.heapLimit) (atomSpace : parsed.finish≤env.atomLimit)
    (queueBound : reader.eval.world.keys.length≤bounds.maxToken)
    (enough : reader.eval.world.keys.length+(cost+1)≤fuel) (instanceEq : caller.inst=env.inst)
    (input : ScanInput w reader.eval.world.keys)
    (valid : ∀ key∈reader.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outputRoom : (hitWorld w 16).output.length+(events.filterMap biosOutput).length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : (hitWorld w 16).events.length+events.length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ actualFinal actions s' m' w' dynamic', PairedReaderState parsed actualFinal sigma ∧
      BrowserRun b actions ⟨s,caller,RepairedReader.applyCall (.atom 23) (mapPtr sigma arguments) (mapPtr sigma environment) caller,w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr sigma value))],w'⟩ ∧
      RawRecordEvaluationState env bounds actualFinal.eval
        (SourceNames.ofReader actualFinal) (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) (extendedByte actualFinal.pending) hits s' m' dynamic' ∧
      Encodable (mapPtr sigma value) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
      ScanInput w' actualFinal.eval.world.keys := by
  obtain ⟨target,targetCost,targetPair⟩:=paired_read_cost browserReaderContext source _ sigma paired.raw
  have targetHeap : target.eval.data.next≤env.heapLimit := by rw [←targetPair.heap.nextEq];exact heapSpace
  have targetAtoms : target.finish≤env.atomLimit := by rw [←targetPair.finish];exact atomSpace
  have actualFound:=paired_original_fetch paired.heap included atoms state found
  have rawCost : RepairedReader.ReadRawFieldsCost browserReaderContext (RepairedReader.readRawState actual)
      (RepairedReader.refreshRawFields target) (mapPtr sigma value) events cost := ⟨target,targetCost,rfl⟩
  obtain ⟨actions,s',m',w',dynamic',run,final,encoded,growth,effects,inputFinal⟩:=
    RepairedReader.raw_apply_read_correct env bounds b rawCost
      (mapPtr sigma arguments) (mapPtr sigma first) (mapPtr sigma tail) (mapPtr sigma environment) actualFound fuel steps pending hits s m caller w dynamic state limits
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
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_apply_read_correct
