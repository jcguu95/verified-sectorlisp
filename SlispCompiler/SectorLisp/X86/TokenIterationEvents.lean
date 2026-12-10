import SectorLisp.X86.GetTokenEchoRequests
import SectorLisp.X86.TokenScanFirmware

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- The actual BX bytes submitted by the scanner's teletype calls. -/
def tokenReaderContext (st : State) : AssemblyReader.ReaderContext :=
  ⟨readByteReg st .bh,readByteReg st .bl⟩

/-- The complete iteration's CPU/firmware frame retains both request bytes.
Page/color are not reselected at the recursive scan call. -/
theorem get_token_iteration_context {semantic : AssemblyLisp.EvalState}
    {before out : State} {key : BiosKey} {world after : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (post : GetTokenIterationPost semantic before out key world after scratch token records finish) :
    tokenReaderContext out = tokenReaderContext before := by
  have bx := post.registers .bx (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,bx]

/-- The computed loop prefix and actual keyboard return establish the echo
entry's represented memory, code, character and BX. The real single/CR echo
witness then gives exactly the reader's key-event sequence. Neither a chosen
output request nor a successful recursive scan is supplied. -/
theorem get_token_iteration_events {semantic : AssemblyLisp.EvalState}
    {before : State} {world : BiosWorld} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip = 88) (firmware : TokenIterationFirmware before world) :
    (.keyboard firmware.keyboard.key :: firmware.echo.events) =
      AssemblyReader.keyEvents (tokenReaderContext before) firmware.keyboard.key := by
  have prefixRun := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols
    ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward
    ready.cs ready.es ready.ss firmware.auxiliary world
  have prefixPost := prefixRun.2.2.2
  have middleSp : (tokenLoopPrefixState firmware.auxiliary before).regs .sp = before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun prefixPost.segments .cs).trans ready.cs
  have middleSs := (congrFun prefixPost.segments .ss).trans ready.ss
  have layout : InterruptLayout (tokenLoopPrefixState firmware.auxiliary before) :=
    ⟨middleSs,by rw [middleSp]; have lower := ready.lower; omega,
      by rw [middleSp]; exact ready.upper⟩
  have keyboardRun := keyboard_firmware_witness_execution firmware.keyboard layout
    prefixRun.2.2.1 prefixPost.entry
  have keyboardPost := keyboardRun.2.2
  have keyboardRep := get_token_keyboard_eval_memory prefixPost.represented layout keyboardPost
    (by intro symbol car cdr defined; rw [middleSp];
        have extent := ready.atomicSeparate symbol car cdr defined; omega)
  have keyboardCode := get_token_keyboard_code layout keyboardPost prefixRun.2.2.1 middleCs
  have echoEvents := get_token_echo_witness_events firmware.echo keyboardRep.heap keyboardCode
    keyboardPost.entry ((congrFun keyboardPost.segments .cs).trans middleCs)
    ((congrFun keyboardPost.segments .ss).trans middleSs)
    (by rw [keyboardPost.stack,middleSp]; exact ready.lower)
    (by rw [keyboardPost.stack,middleSp]; exact ready.upper)
    (get_token_keyboard_ascii keyboardPost)
  have bx : (iretData firmware.keyboard.exited).regs .bx = before.regs .bx :=
    (keyboardPost.registers .bx (by decide)).trans
      (prefixPost.registers .bx (by decide) (by decide) (by decide))
  have contextSame : tokenReaderContext (iretData firmware.keyboard.exited) =
      tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,bx]
  change firmware.echo.events =
    (AssemblyReader.keyRequests (tokenReaderContext (iretData firmware.keyboard.exited))
      firmware.keyboard.key).map BiosEvent.teletype at echoEvents
  rw [contextSame] at echoEvents
  change (.keyboard firmware.keyboard.key :: firmware.echo.events) =
    (.keyboard firmware.keyboard.key ::
      (AssemblyReader.keyRequests (tokenReaderContext before) firmware.keyboard.key).map BiosEvent.teletype)
  rw [echoEvents]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_iteration_context
#print axioms SectorLisp.X86.get_token_iteration_events
