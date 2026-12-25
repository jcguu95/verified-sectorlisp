import SlispCompiler.Correctness.FullImageGetTokenFiniteScan
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- Observable original keys and requested character bytes from the actual trace.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardEvents (events : List BiosEvent) : List BiosKey :=
  events.filterMap (fun event => match event with | .keyboard key => some key | .teletype _ => none)
def fullImageTeletypeCharacters (events : List BiosEvent) : List Byte :=
  events.filterMap (fun event => match event with | .keyboard _ => none | .teletype request => some request.character)
def fullImageKeyEchoCharacters (key : BiosKey) : List Byte :=
  if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]
theorem fullImageKeyboardEvents_append (first last : List BiosEvent) :
    fullImageKeyboardEvents (first++last) = fullImageKeyboardEvents first++fullImageKeyboardEvents last := by
  simp only [fullImageKeyboardEvents,List.filterMap_append]
theorem fullImageTeletypeCharacters_append (first last : List BiosEvent) :
    fullImageTeletypeCharacters (first++last) = fullImageTeletypeCharacters first++fullImageTeletypeCharacters last := by
  simp only [fullImageTeletypeCharacters,List.filterMap_append]
theorem fullImageKeyboardEvents_service (key : BiosKey) (requests : List TeletypeRequest) :
    fullImageKeyboardEvents (.keyboard key::requests.map BiosEvent.teletype) = [key] := by
  have erased : fullImageKeyboardEvents (requests.map BiosEvent.teletype) = [] := by
    induction requests with | nil => rfl | cons first rest ih => simpa [fullImageKeyboardEvents] using ih
  simpa [fullImageKeyboardEvents] using congrArg (List.cons key) erased
theorem fullImageTeletypeCharacters_service (key : BiosKey) (requests : List TeletypeRequest) :
    fullImageTeletypeCharacters (.keyboard key::requests.map BiosEvent.teletype) = requests.map TeletypeRequest.character := by
  have extracted : fullImageTeletypeCharacters (requests.map BiosEvent.teletype) = requests.map TeletypeRequest.character := by
    induction requests with | nil => rfl | cons first rest ih => simpa [fullImageTeletypeCharacters] using congrArg (List.cons first.character) ih
  simpa [fullImageTeletypeCharacters] using extracted
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageKeyboardEvents_append
#print axioms SlispCompiler.Correctness.fullImageTeletypeCharacters_append
#print axioms SlispCompiler.Correctness.fullImageKeyboardEvents_service
#print axioms SlispCompiler.Correctness.fullImageTeletypeCharacters_service
