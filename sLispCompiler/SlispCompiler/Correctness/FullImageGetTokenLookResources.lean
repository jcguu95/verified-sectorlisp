import SlispCompiler.Correctness.FullImageGetTokenLookBytes
import SectorLisp.X86.GetTokenLoopDispatch
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual relocated MOV AL,DL/CMP AL,32 retains the live scanner resources.
Aided by Muse Spark and Codex. -/
private theorem literal_step {image : Image} {before : State} {target : Nat}
    {b0 b1 : Nat} {instruction : RuntimeCore.Instruction}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 2 = [b0,b1].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 target)
    (small0 : b0 < 256) (small1 : b1 < 256)
    (decode : ∀ tail : List Nat, ArchitectureCore.decode ([b0,b1]++tail) = some (.base instruction,2)) :
    ArchitectureCore.Step before (RuntimeCore.execute false instruction 2 before) := by
  have loaded : ∀ i byte, ([b0,b1].map (BitVec.ofNat 8) : List Byte)[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+i))) = byte := by
    intro i byte selected
    have bound : i < 2 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have same := congrArg (fun bytes : List Byte => bytes[i]?) window
    simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
    have memory := code (target-image.layout.codeStart+i) byte same
    have address : image.layout.codeStart+(target-image.layout.codeStart+i)=target+i := by omega
    simpa only [address] using memory
  have m0 := loaded 0 (BitVec.ofNat 8 b0) (by rfl)
  have m1 := loaded 1 (BitVec.ofNat 8 b1) (by rfl)
  have fetched : (fetch before).take 2 = [b0,b1] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 2 = [0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+0) from BitVec.ofNat_add_ofNat target 0,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+1) from BitVec.ofNat_add_ofNat target 1]
    rw [m0,m1]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small0,Nat.mod_eq_of_lt small1]
  have decoded := decode ((fetch before).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base instruction,2,decoded,.base false _ 2 before⟩

private theorem look_frame (before : State) :
    (getTokenLoopLook before).memory = before.memory ∧
    (getTokenLoopLook before).segments = before.segments ∧
    (getTokenLoopLook before).flags = before.flags ∧
    (∀ reg, reg ≠ .ax → (getTokenLoopLook before).regs reg = before.regs reg) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro reg apart
  exact writeByteReg_other_word before .al _ reg apart

private theorem cmp_frame (before : State) :
    (getTokenLoopSpace before).memory = (getTokenLoopLook before).memory ∧
    (getTokenLoopSpace before).segments = (getTokenLoopLook before).segments ∧
    (getTokenLoopSpace before).regs = (getTokenLoopLook before).regs ∧
    (getTokenLoopSpace before).flags.direction = (getTokenLoopLook before).flags.direction := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Current full-image resources survive the actual scanner look and compare. -/
theorem FullImageExecutionPre.native_token_look_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (getTokenLoopSpace before) limit reserve := by
  have look := look_frame before
  have lookPre := pre.scratch_readonly (out := getTokenLoopLook before) compiled look.1 look.2.1
    (look.2.2.2 .cx (by decide)) (look.2.2.2 .bp (by decide))
    (look.2.2.2 .sp (by decide)) (look.2.2.2 .bx (by decide)) (congrArg Flags.direction look.2.2.1)
  have cmp := cmp_frame before
  exact lookPre.scratch_readonly (out := getTokenLoopSpace before) compiled cmp.1 cmp.2.1
    (congrFun cmp.2.2.1 .cx) (congrFun cmp.2.2.1 .bp)
    (congrFun cmp.2.2.1 .sp) (congrFun cmp.2.2.1 .bx) cmp.2.2.2

/-- Actual relocated label20 reaches the real JBE, with AL and condition
computed from the current DL. The endpoint retains RAM/queue/resources/DI. -/
theorem fullCompile_getToken_look_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Steps 2 before (getTokenLoopSpace before) ∧
    FullImageExecutionPre image semantic (getTokenLoopSpace before) limit reserve ∧
    FullImageKeyboardEnvironment (getTokenLoopSpace before) world cursor ∧
    (getTokenLoopSpace before).ip = BitVec.ofNat 16 (target+4) ∧
    readByteReg (getTokenLoopSpace before) .al = readByteReg before .dl ∧
    conditionHolds (getTokenLoopSpace before).flags .belowOrEqual = decide ((readByteReg before .dl).toNat ≤ 32) ∧
    (getTokenLoopSpace before).memory = before.memory ∧
    (getTokenLoopSpace before).regs .di = before.regs .di := by
  obtain ⟨actual,next,actualFound,_,base,window,_⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have firstWindow := congrArg (List.take 2) window
  have secondWindow := congrArg (fun bytes : List Byte => (bytes.drop 2).take 2) window
  have look := look_frame before
  have cmp := cmp_frame before
  have lookCode : CodeBytesLoaded image (getTokenLoopLook before) := by
    simpa only [CodeBytesLoaded,look.1,look.2.1] using pre.nativeCode
  have lookCs := (congrFun look.2.1 .cs).trans pre.codeSegment
  have lookIp : (getTokenLoopLook before).ip = BitVec.ofNat 16 (target+2) := by
    change before.ip+2 = _
    rw [entry]
    exact BitVec.ofNat_add_ofNat target 2
  have relative : target+2-image.layout.codeStart = target-image.layout.codeStart+2 := by omega
  have first : ArchitectureCore.Step before (getTokenLoopLook before) :=
    literal_step base (by simpa [List.take_take] using firstWindow) pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;rfl)
  have second : ArchitectureCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    literal_step (by omega) (by simpa [List.drop_take,List.take_take,List.drop_drop,relative] using secondWindow)
      lookCode lookCs lookIp (by decide) (by decide) (by intro tail;rfl)
  have finalIp : (getTokenLoopSpace before).ip = BitVec.ofNat 16 (target+4) := by
    change (getTokenLoopLook before).ip+2 = _
    rw [lookIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have character : readByteReg (getTokenLoopLook before) .al = readByteReg before .dl := readByteReg_write_same before .al _
  have finalCharacter : readByteReg (getTokenLoopSpace before) .al = readByteReg before .dl := by
    simpa only [readByteReg,cmp.2.2.1] using character
  have below : conditionHolds (getTokenLoopSpace before).flags .belowOrEqual = decide ((readByteReg before .dl).toNat ≤ 32) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg (getTokenLoopLook before) .al) (BitVec.ofNat 8 32) (getTokenLoopLook before).flags) .belowOrEqual = _
    rw [character]
    exact token_byte_cmp_below _ _ _
  have memory := cmp.1.trans look.1
  exact ⟨.succ first (.succ second (.zero _)),pre.native_token_look_compare compiled,
    keyboard.memory_frame memory,finalIp,finalCharacter,below,memory,
    (congrFun cmp.2.2.1 .di).trans (look.2.2.2 .di (by decide))⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.native_token_look_compare
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_compare
