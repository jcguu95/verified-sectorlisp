import SectorLisp.X86.GetTokenLoopStoreFrames
import SectorLisp.X86.GetTokenLoopSpace
import SectorLisp.X86.GetTokenLoopNonspace
import SectorLisp.X86.TokenScanSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The actual repeat starts at88 and keeps the current DI. The selected
auxiliary flag is exactly the allowed AF choice of XOR AX,AX at96. -/
def tokenLoopPrefixState (auxiliary : Bool) (before : State) : State :=
  if (readByteReg before .dl).toNat≤32 then getTokenLoopKeyboard auxiliary before
  else getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)

def tokenLoopPrefixCount (pending : Byte) : Nat := if pending.toNat≤32 then 4 else 6

structure TokenLoopPrefixPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=98
  function : out.regs .ax=0
  represented : EvalMemoryRep semantic out
  «prefix» : TokenPrefixRep out scratch (appendTokenByte (readByteReg before .dl) token)
  symbols : SymbolScanRep out 0 records finish
  destination : out.regs .di=BitVec.ofNat 16 (scratch+(appendTokenByte (readByteReg before .dl) token).length)
  savedCharacter : out.regs .si=if (readByteReg before .dl).toNat≤32 then before.regs .si else (getTokenLoopLook before).regs .ax
  pending : readByteReg out .dl=readByteReg before .dl
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, offset.toNat+1<32768 → loadWord out .ss offset=loadWord before .ss offset

/-- One real append/no-append prefix88→98, with the full token, symbol scan,
heap/cache and caller words. The token increment is computed from pending DL;
no keyboard answer or successful token run is assumed. BIOS work begins only
after this prefix. Every selected permitted XOR AF value yields this run. -/
theorem get_token_loop_prefix_execution {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch : Nat} {token : List Byte} {records : List (Nat × List Byte)} {finish : Nat}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish)
    (destination : before.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536)
    (high : 32768+4*semantic.data.next≤(before.regs .di).toNat)
    (code : RuntimeCodeLoaded before) (entry : before.ip=88) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps (tokenLoopPrefixCount (readByteReg before .dl)) before (tokenLoopPrefixState auxiliary before) ∧
      BiosExecution (tokenLoopPrefixCount (readByteReg before .dl)) before (tokenLoopPrefixState auxiliary before) world world [] ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish := by
  by_cases space : (readByteReg before .dl).toNat≤32
  · have run := get_token_loop_space_execution rep prefixRep code entry space auxiliary world
    have post := run.2.2.2.2.2.1
    have symbols : SymbolScanRep (getTokenLoopKeyboard auxiliary before) 0 records finish := by
      apply symbol_scan_frame scan
      intro offset inside
      rw [post.memory,post.segments]
    have fullPost : TokenLoopPrefixPost semantic before (getTokenLoopKeyboard auxiliary before) scratch token records finish := by
      refine ⟨post.entry,post.function,run.2.2.2.1,?_,symbols,?_,?_,?_,post.segments,?_,post.direction,post.interrupt,post.trap,?_⟩
      · simpa only [appendTokenByte,if_pos space] using run.2.2.2.2.1
      · simpa only [appendTokenByte,if_pos space] using (post.registers .di (by decide)).trans destination
      · simpa only [if_pos space] using post.registers .si (by decide)
      · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
        rw [post.registers .dx (by decide)]
      · intro reg notAx notSi notDi
        exact post.registers reg notAx
      · intro offset bound
        simp only [loadWord,post.memory,post.segments]
    simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_pos space] using
      And.intro run.1 (And.intro run.2.1 (And.intro run.2.2.1 fullPost))
  · have nonspace : 32<(readByteReg before .dl).toNat := by omega
    have dispatch := get_token_loop_dispatch_execution code entry world
    have frame := dispatch.2.2.2.1
    have middleIp : (getTokenLoopSkip before).ip=94 := by simpa only [if_neg space] using frame.entry
    have middleCs : (getTokenLoopSkip before).segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
    have middleEs : (getTokenLoopSkip before).segments .es=0x7c0 := (congrFun frame.segments .es).trans es
    have middleSs : (getTokenLoopSkip before).segments .ss=0x7c0 := (congrFun frame.segments .ss).trans ss
    have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      exact high
    have tail := get_token_store_tail_execution dispatch.2.2.1 middleIp (frame.direction.trans forward)
      middleCs middleEs (by omega) auxiliary world
    have run : BiosExecution 6 before (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world world [] := by
      simpa only [List.nil_append] using bios_execution_append dispatch.2.1 tail.2.1
    obtain ⟨anyOut,anySteps,anyBios,anyCode,anyRep,anyPrefix,anyPost,anyDi,allActual⟩ :=
      get_token_loop_nonspace_execution rep prefixRep destination room high code entry nonspace forward cs es world
    obtain ⟨actualAux,actualEq,actualBios,actualCode,actualRep,actualPrefix,actualPost,actualDi⟩ :=
      allActual _ (bios_execution_steps run)
    have middleScan := get_token_loop_dispatch_symbol_scan scan frame
    have middleDs : (getTokenLoopSkip before).segments .ds=0x7c0 := (congrFun frame.segments .ds).trans rep.heap.ds
    have storedScan := get_token_store_symbol_scan middleScan middleDs middleEs (by omega)
    have storeSegments : (getTokenStore (getTokenLoopSkip before)).segments=(getTokenLoopSkip before).segments := rfl
    have symbols : SymbolScanRep (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) 0 records finish := by
      apply symbol_scan_frame storedScan
      intro offset inside
      rw [actualPost.memory,actualPost.segments,storeSegments]
    have fullPost : TokenLoopPrefixPost semantic before (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) scratch token records finish := by
      refine ⟨actualPost.entry,actualPost.function,actualRep,?_,symbols,?_,?_,?_,actualPost.segments.trans frame.segments,
        ?_,actualPost.direction.trans frame.direction,actualPost.interrupt.trans frame.interrupt,actualPost.trap.trans frame.trap,?_⟩
      · simpa only [appendTokenByte,if_neg space] using actualPrefix
      · simp only [appendTokenByte,if_neg space,List.length_append,List.length_singleton]
        rw [actualDi,destination]
        change BitVec.ofNat 16 (scratch+token.length)+BitVec.ofNat 16 1=BitVec.ofNat 16 (scratch+(token.length+1))
        rw [BitVec.ofNat_add_ofNat]
        simp only [Nat.add_assoc]
      · simpa only [if_neg space] using actualPost.savedCharacter.trans frame.accumulator
      · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
        rw [actualPost.registers .dx (by decide) (by decide) (by decide),frame.registers .dx (by decide)]
      · intro reg notAx notSi notDi
        exact (actualPost.registers reg notAx notSi notDi).trans (frame.registers reg notAx)
      · intro offset bound
        have storedWord := get_token_store_stack_word middleEs middleSs (by omega) bound
        have sameWord : loadWord (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) .ss offset=
            loadWord (getTokenStore (getTokenLoopSkip before)) .ss offset := by
          simp only [loadWord,actualPost.memory,actualPost.segments,storeSegments]
        exact sameWord.trans (storedWord.trans (get_token_loop_dispatch_word frame .ss offset))
    simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_neg space] using
      And.intro (bios_execution_steps run) (And.intro run (And.intro actualCode fullPost))

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_prefix_execution
