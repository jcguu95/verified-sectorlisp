import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.GetTokenEchoPost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Echo environment evidence follows the actual source AL branch. Its
fields are only finite firmware paths/ABI observations. The CR second service
starts from the real first IRET/CMP/JE/XOR state with its actual AF choice. -/
inductive GetTokenEchoFirmwareWitness (before : State) (world : BiosWorld) where
  | single (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
      (video : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall before)) world)
  | cr (isCr : readByteReg before .al=BitVec.ofNat 8 13)
      (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall before)) world)
      (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)

def GetTokenEchoFirmwareWitness.count {before : State} {world : BiosWorld} : GetTokenEchoFirmwareWitness before world → Nat
  | .single _ video => video.firmwareCount+9
  | .cr _ first _ second => first.firmwareCount+second.firmwareCount+15

def GetTokenEchoFirmwareWitness.out {before : State} {world : BiosWorld} : GetTokenEchoFirmwareWitness before world → State
  | .single _ video => putCharReturn (iretData video.exited)
  | .cr _ _ _ second => putCharReturn (iretData second.exited)

def GetTokenEchoFirmwareWitness.after {before : State} {world : BiosWorld} : GetTokenEchoFirmwareWitness before world → BiosWorld
  | .single _ video => video.after
  | .cr _ _ _ second => second.after

def GetTokenEchoFirmwareWitness.events {before : State} {world : BiosWorld} : GetTokenEchoFirmwareWitness before world → List BiosEvent
  | .single _ video => [.teletype video.request]
  | .cr _ first _ second => [.teletype first.request,.teletype second.request]

/-- Every supplied finite serviced echo witness yields its real complete
100→105 execution and unified post. There is no supplied successful echo run,
Lisp result or recursive machine IH. Inhabiting the witness is an explicit
external termination/ABI condition; physical firmware has not been verified. -/
theorem get_token_echo_witness_execution {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (witness : GetTokenEchoFirmwareWitness before world)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    ArchitectureCore.Steps witness.count before witness.out ∧
      BiosExecution witness.count before witness.out world witness.after witness.events ∧
      GetTokenEchoPost semantic before witness.out scratch token records finish := by
  cases witness with
  | single notCr video =>
    have run := get_token_echo_single_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate notCr
      video.valid video.firmware video.returned video.service video.abi
    exact ⟨run.1,run.2.1,get_token_echo_single_post notCr run.2.2⟩
  | cr isCr first auxiliary second =>
    have run := get_token_echo_cr_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate isCr
      first.valid first.firmware first.returned first.service first.abi auxiliary
      second.valid second.firmware second.returned second.service second.abi
    exact ⟨run.1,run.2.1,get_token_echo_cr_post isCr run.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_witness_execution
