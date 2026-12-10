import SlispCompiler.X86Interpreter

open SectorLisp.X86 SlispCompiler.X86Interpreter

private def bytes (values : List Nat) : ByteArray :=
  ByteArray.mk (values.map UInt8.ofNat).toArray

private def manifest (code : ByteArray) : Manifest := {
  segment := 1984, code_segment := 8192, entry := 4096, code_start := 4096
  code_bytes := code.size, exit := 4096+code.size
  initial_cx := 32768, initial_dx := 0, initial_sp := 32768, source_root := 0
  heap_error := none, stack_error := none, symbol_error := none
  runtime_code := [], data := [] }

private def check (name : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS interpreter {name}"

private def rejected (result : Except String Machine) : Bool :=
  match result with | .error _ => true | .ok _ => false

def main : IO Unit := do
  let code := bytes [0xb8,0x34,0x12]
  let configuration := manifest code
  let machine ← match load configuration code with
    | .ok value => pure value | .error error => throw (IO.userError error)
  let result := run configuration [] false 1 machine
  check "MOV and exact-fuel exit" (result.reason == "exit" &&
    result.machine.state.regs .ax == 0x1234 && result.machine.instructions == 1)
  check "word range" (rejected (load {configuration with initial_sp := 65536} code))
  check "binary length" (rejected (load {configuration with code_bytes := 2} code))
  check "segment capacity" (rejected (load {configuration with code_start := 65535} code))
  check "data byte range" (rejected (load {configuration with data := [⟨0,256⟩]} code))
  check "runtime offset range" (rejected (load {configuration with runtime_code := [⟨65536,0⟩]} code))
  let unsupported := bytes [0xf4]
  let unsupportedMeta := manifest unsupported
  let .ok unsupportedMachine := load unsupportedMeta unsupported
    | throw (IO.userError "load unsupported fixture")
  check "explicit unsupported instruction" ((run unsupportedMeta [] false 1
    unsupportedMachine).reason == "unsupported-instruction")
  let loop := bytes [0xeb,0xfe]
  let loopMeta := manifest loop
  let .ok loopMachine := load loopMeta loop | throw (IO.userError "load loop fixture")
  let loopResult := run loopMeta [] false 7 loopMachine
  check "fuel terminal" (loopResult.reason == "fuel" && loopResult.machine.instructions == 7)
  let keyboard := bytes [0xcd,0x16]
  let keyboardMeta := manifest keyboard
  let .ok keyboardMachine := load keyboardMeta keyboard | throw (IO.userError "load keyboard fixture")
  check "keyboard EOF" ((run keyboardMeta [] false 7 keyboardMachine).reason == "keyboard-eof")
  let .ok wrapping := load {configuration with segment := 65535, data := [⟨16,77⟩]} code
    | throw (IO.userError "load wrapping fixture")
  check "20-bit physical wrap" (wrapping.state.memory 0 == 77)
  let large := bytes ((List.replicate 300 [0xb8,0x34,0x12]).flatten)
  let largeMeta := manifest large
  let .ok largeMachine := load largeMeta large | throw (IO.userError "load large fixture")
  let largeResult := run largeMeta [] false 300 largeMachine
  check "no 512-byte limit" (large.size == 900 && largeResult.reason == "exit" &&
    largeResult.machine.instructions == 300 && largeResult.machine.state.regs .ax == 0x1234)
  IO.println "ALL 11 INTERPRETER LOADER/EXECUTION CHECKS PASSED; tested-not-proved"
