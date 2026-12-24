import SectorLispWasm.ReadKey
import SectorLisp.AssemblyRead

namespace SectorLisp.WasmBridge
open Wasm

def browserReaderContext : AssemblyReader.ReaderContext := ⟨0,2⟩
def projectedReaderEvent : X86.BiosEvent → HostEvent
  | .keyboard key => .keyboard (extendedByte key.ascii) (extendedByte key.scan)
  | .teletype request => projectedRequest request

theorem read_key_requests_print (key : X86.BiosKey) :
    AssemblyReader.keyRequests browserReaderContext key =
      AssemblyPrinter.characterRequests browserPrintContext key.ascii := by
  by_cases cr : key.ascii = BitVec.ofNat 8 13 <;>
    simp [AssemblyReader.keyRequests,AssemblyPrinter.characterRequests,
      browserReaderContext,browserPrintContext,cr]

/-- Browser echo requests are the existing reader's requests, including CR then LF. -/
theorem read_key_request_bytes (key : X86.BiosKey) :
    characterBytes (extendedByte key.ascii) =
      (AssemblyReader.keyRequests browserReaderContext key).map (fun r => extendedByte r.character) := by
  rw [read_key_requests_print]; exact character_request_bytes key.ascii

/-- Keyboard precedes every echo event. The browser representation has scan byte zero. -/
theorem read_key_world_observations (w : HostWorld) (key : X86.BiosKey) (scan : key.scan = 0) :
    (readKeyWorld w (extendedByte key.ascii)).output = w.output ++
      (AssemblyReader.keyRequests browserReaderContext key).map (fun r => extendedByte r.character) ∧
    (readKeyWorld w (extendedByte key.ascii)).events = w.events ++
      (AssemblyReader.keyEvents browserReaderContext key).map projectedReaderEvent ∧
    (readKeyWorld w (extendedByte key.ascii)).keys = w.keys ∧
    (readKeyWorld w (extendedByte key.ascii)).position = w.position+1 ∧
    (readKeyWorld w (extendedByte key.ascii)).mutations = w.mutations := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · exact congrArg (w.output ++ ·) (read_key_request_bytes key)
  · have echo : (characterBytes (extendedByte key.ascii)).map (fun x => HostEvent.teletype x 0 2) =
        (AssemblyReader.keyRequests browserReaderContext key).map projectedRequest :=
      by rw [read_key_requests_print]; exact character_request_events key.ascii
    simp only [readKeyWorld,characterWorld,hitWorld,keyEventWorld,consumedKeyWorld,
      AssemblyReader.keyEvents,List.map_cons,projectedReaderEvent,scan,extendedByte,
      List.append_assoc,List.cons_append,List.nil_append,List.map_map,Function.comp_def,
      BitVec.toNat_ofNat,Nat.reduceMod,BitVec.ofNat_eq_ofNat]
    exact congrArg (fun events => w.events ++ .keyboard (extendedByte key.ascii) 0 :: events) echo

/-- A zero scan byte makes the original raw BIOS cache word equal the browser key. -/
theorem read_key_cache_word (key : X86.BiosKey) (scan : key.scan = 0) :
    BitVec.ofNat 32 key.word.toNat = extendedByte key.ascii := by
  have bound := key.ascii.isLt
  simp [X86.BiosKey.word,scan,extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show key.ascii.toNat < 65536 by omega)]

/-- The source and machine normalize only the returned/pending byte, not the raw cache. -/
theorem read_key_normalized_byte (byte : X86.Byte) :
    normalizedCharacter (extendedByte byte) = extendedByte (X86.normalizeEchoByte byte) := by
  by_cases cr : byte=BitVec.ofNat 8 13
  · have word := (extended_byte_cr byte).2 cr
    simp only [normalizedCharacter,X86.normalizeEchoByte,cr,word,ite_true]; rfl
  · have word : extendedByte byte ≠ 13 := fun h => cr ((extended_byte_cr byte).1 h)
    simp only [normalizedCharacter,X86.normalizeEchoByte,cr,word,ite_false]

/-- Full actual call25 implements the existing reader's key/cache/ordered echo specification.
This is a key-step theorem; it does not assume or claim complete scanner or READ correctness. -/
theorem read_key_refines (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (key : X86.BiosKey) (cache : Global)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (cacheLookup : s.globals[env.cacheAddress]? = some cache)
    (found : w.keys[w.position]? = some (extendedByte key.ascii))
    (scan : key.scan = 0) (ascii : key.ascii.toNat ≤ 127)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyReader.keyRequests browserReaderContext key).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyReader.keyEvents browserReaderContext key).length ≤ 524288) :
    ∃ acts, ∃ s' w', BrowserRun b acts ⟨s,caller,[.basic (.call 25)],w⟩
      ⟨s',caller,[const32 (extendedByte (X86.normalizeEchoByte key.ascii))],w'⟩ ∧
      s'.globals[env.cacheAddress]? = some {cache with val := .int32 (BitVec.ofNat 32 key.word.toNat)} ∧
      s'.mems = s.mems ∧ s'.funcs = s.funcs ∧ s'.tables = s.tables ∧
      (∀ index, env.cacheAddress ≠ index → s'.globals[index]? = s.globals[index]?) ∧
      w'.output = w.output ++ (AssemblyReader.keyRequests browserReaderContext key).map (fun r => extendedByte r.character) ∧
      w'.events = w.events ++ (AssemblyReader.keyEvents browserReaderContext key).map projectedReaderEvent ∧
      w'.keys = w.keys ∧ w'.position = w.position+1 ∧ w'.mutations = w.mutations := by
  have length : (characterBytes (extendedByte key.ascii)).length =
      (AssemblyReader.keyRequests browserReaderContext key).length := by
    rw [read_key_request_bytes,List.length_map]
  have wordBound : (extendedByte key.ascii).toNat ≤ 127 := by
    have bound := key.ascii.isLt
    simp only [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show key.ascii.toNat < 4294967296 by omega)]
    exact ascii
  obtain ⟨acts,run⟩ := read_key_correct env b s caller w (extendedByte key.ascii) cache instanceEq funcs cacheLookup
    found wordBound noMutations (by rw [length]; exact outputRoom)
    (by rw [length]; simp only [AssemblyReader.keyEvents,List.length_cons,List.length_map] at eventRoom; omega)
  obtain ⟨cacheValue,others,memory,functions,tables⟩ :=
    read_key_store_observations env s cache (extendedByte key.ascii) cacheLookup
  obtain ⟨output,events,keys,position,mutations⟩ := read_key_world_observations w key scan
  refine ⟨acts,_,_,?_,?_,memory,functions,tables,others,output,events,keys,position,mutations⟩
  · simpa only [read_key_normalized_byte] using run
  · rw [read_key_cache_word key scan]; exact cacheValue

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_key_requests_print
#print axioms SectorLisp.WasmBridge.read_key_request_bytes
#print axioms SectorLisp.WasmBridge.read_key_world_observations
#print axioms SectorLisp.WasmBridge.read_key_cache_word
#print axioms SectorLisp.WasmBridge.read_key_normalized_byte
#print axioms SectorLisp.WasmBridge.read_key_refines
