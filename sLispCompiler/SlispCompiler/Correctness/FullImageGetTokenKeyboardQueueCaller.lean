import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Native MOV/CALL from current compiled bytes, independent of a legacy
six-byte firmware frame. Aided by Muse Spark and Codex. -/
private theorem nativeGetTokenKeyboardCallLoaded_of_code {image : Image}
    {machine : State} {target rawTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 9 =
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeGetTokenKeyboardCallLoaded image machine target rawTarget := by
  intro i byte selected
  have expectedLength :
      (([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8)).length = 9 := by
    simp [relativeBytes,wordBytes]
  have bound : i < 9 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    rw [expectedLength] at inside
    exact inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) window
  simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
  have memoryByte := loaded (target-image.layout.codeStart+i) byte same
  have address : image.layout.codeStart+
      (target-image.layout.codeStart+i) = target+i := by omega
  simpa [address] using memoryByte

private theorem nativeGetToken_cache_step {image : Image} {machine : State}
    {target rawTarget : Nat}
    (loaded : NativeGetTokenKeyboardCallLoaded image machine target rawTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    ArchitectureCore.Step machine (fullImageGetTokenKeyboardCached machine) ∧
      RuntimeCore.Step machine (fullImageGetTokenKeyboardCached machine) := by
  have b0 := loaded 4 (BitVec.ofNat 8 0x89) (by
    simp [relativeBytes,wordBytes])
  have b1 := loaded 5 (BitVec.ofNat 8 0xc5) (by
    simp [relativeBytes,wordBytes])
  have fetched : (fetch machine).take 2 = [0x89,0xc5] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 2 = [0,1] := by decide
    rw [range]
    simp only [List.map_cons,List.map_nil]
    rw [cs,ip]
    have address (i : Nat) :
        BitVec.ofNat 16 (target+4) + BitVec.ofNat 16 i =
          BitVec.ofNat 16 (target+(4+i)) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+4) i
    rw [address 0,address 1]
    simp only [b0,b1,BitVec.toNat_ofNat]
  have decoded : ArchitectureCore.decode
      ([0x89,0xc5] ++ (fetch machine).drop 2) =
        some (.base nativeGetTokenCacheInstruction,2) := by rfl
  rw [← fetched,List.take_append_drop] at decoded
  have actual : ArchitectureCore.Step machine
      (fullImageGetTokenKeyboardCached machine) :=
    ⟨.base nativeGetTokenCacheInstruction,2,decoded,
      .base false nativeGetTokenCacheInstruction 2 machine⟩
  have recognized : RuntimeCore.decode (fetch machine) =
      some (nativeGetTokenCacheInstruction,2) := by
    have certificate : RuntimeCore.decode
        ([0x89,0xc5] ++ (fetch machine).drop 2) =
          some (nativeGetTokenCacheInstruction,2) := by rfl
    rwa [← fetched,List.take_append_drop] at certificate
  exact ⟨actual,ArchitectureCore.base_step_restrict recognized actual⟩

private theorem nativeGetToken_raw_call_step {image : Image} {machine : State}
    {target rawTarget : Nat}
    (loaded : NativeGetTokenKeyboardCallLoaded image machine target rawTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    ArchitectureCore.Step machine
        (fullImageGetTokenRawCalled machine target rawTarget) ∧
      RuntimeCore.Step machine
        (fullImageGetTokenRawCalled machine target rawTarget) := by
  let displacement := (rawTarget+65536-(target+9)) % 65536
  have b0 := loaded 6 (BitVec.ofNat 8 0xe8) (by
    simp [relativeBytes,wordBytes])
  have b1 := loaded 7 (BitVec.ofNat 8 (displacement % 256)) (by
    simp [relativeBytes,wordBytes,displacement])
  have b2 := loaded 8 (BitVec.ofNat 8 (displacement / 256 % 256)) (by
    simp [relativeBytes,wordBytes,displacement])
  have fetched : (fetch machine).take 3 =
      [0xe8,displacement % 256,displacement / 256 % 256] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 3 = [0,1,2] := by decide
    rw [range]
    simp only [List.map_cons,List.map_nil]
    rw [cs,ip]
    have address (i : Nat) :
        BitVec.ofNat 16 (target+6) + BitVec.ofNat 16 i =
          BitVec.ofNat 16 (target+(6+i)) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+6) i
    rw [address 0,address 1,address 2]
    simp only [b0,b1,b2,BitVec.toNat_ofNat]
    have lowBound : displacement % 256 < 256 := Nat.mod_lt _ (by decide)
    have highBound : displacement / 256 % 256 < 256 :=
      Nat.mod_lt _ (by decide)
    simp only [Nat.mod_eq_of_lt (by decide : 232 < 256),
      Nat.mod_eq_of_lt lowBound,Nat.mod_eq_of_lt highBound]
  have displacementBound : displacement < 65536 := by
    exact Nat.mod_lt _ (by decide)
  have displacementBytes : displacement % 256 +
      256 * (displacement / 256 % 256) = displacement := by omega
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 displacement),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,displacement % 256,displacement / 256 % 256] ++
          (fetch machine).drop 3) =
        some (.callRelative (BitVec.ofNat 16 displacement),3) := by
      change some (SectorLisp.X86.Instruction.callRelative (BitVec.ofNat 16
        (displacement % 256 + 256 * (displacement / 256 % 256))),3) = _
      rw [displacementBytes]
    rw [← fetched,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (nativeGetTokenRawCallInstruction target rawTarget),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode nativeGetTokenRawCallInstruction
      nativeGetTokenRawCallDisplacement
    rw [core]
  have actual : ArchitectureCore.Step machine
      (fullImageGetTokenRawCalled machine target rawTarget) :=
    ⟨.base (nativeGetTokenRawCallInstruction target rawTarget),3,decoded,
      .base false _ 3 machine⟩
  have recognized : RuntimeCore.decode (fetch machine) =
      some (nativeGetTokenRawCallInstruction target rawTarget,3) := by
    unfold RuntimeCore.decode LogicCore.decode FullCore.decode
      nativeGetTokenRawCallInstruction nativeGetTokenRawCallDisplacement
    rw [core]
  exact ⟨actual,ArchitectureCore.base_step_restrict recognized actual⟩

private theorem nativeGetTokenKeyboardCall_target_bound {image : Image}
    {target rawTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 9 =
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536) :
    target+9 ≤ 65536 := by
  have lengthEq := congrArg List.length window
  simp [relativeBytes,wordBytes] at lengthEq
  omega


/-- Any actual post-keyboard state with current compiler bytes executes the
MOV BP,AX and relocated near CALL. No firmware history is a premise. -/
theorem fullCompile_getToken_native_cache_call {text : String} {image : Image}
    {machine : State} {target : Nat} (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 21 = .ok target)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    let cached := fullImageGetTokenKeyboardCached machine
    let called := fullImageGetTokenRawCalled cached target 149
    RuntimeCore.Steps 2 machine called ∧ called.ip = 149 ∧
    called.regs .sp = machine.regs .sp-2 ∧
    loadWord called .ss (called.regs .sp) = BitVec.ofNat 16 (target+9) := by
  obtain ⟨actual, raw, actualFound, rawFound, base, window⟩ := fullCompile_nativeGetTokenKeyboardCallCode compiled
  have same : actual = target := by
    rw [found] at actualFound
    injection actualFound with eq
    exact eq.symm
  subst actual
  have rawExact := fullCompile_rawLabel149 compiled
  have sameRaw : raw = 149 := by
    rw [rawExact] at rawFound
    injection rawFound with eq
    exact eq.symm
  subst raw
  have loaded := nativeGetTokenKeyboardCallLoaded_of_code base window code
  have first := nativeGetToken_cache_step loaded cs ip
  let cached := fullImageGetTokenKeyboardCached machine
  have loadedCached : NativeGetTokenKeyboardCallLoaded image cached target 149 := loaded
  have csCached : cached.segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have ipCached : cached.ip = BitVec.ofNat 16 (target+6) := by
    simp [cached, fullImageGetTokenKeyboardCached, nativeGetTokenCacheInstruction,
      RuntimeCore.execute, LogicCore.execute, FullCore.execute, SectorLisp.X86.execute,
      writeOperand, readOperand, setIp, setReg, ip, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  have last := nativeGetToken_raw_call_step loadedCached csCached ipCached
  have bound := nativeGetTokenKeyboardCall_target_bound base window (fullCompile_loaderCertificate compiled).addresses.codeBound
  exact ⟨.succ first.2 (.succ last.2 (.zero _)),
    fullImageGetTokenRawCalled_ip bound (by decide) ipCached,
    fullImageGetTokenRawCalled_sp, fullImageGetTokenRawCalled_returnWord ipCached⟩

private theorem native_cache_call_character_frame (machine : State) (target : Nat) :
    readByteReg (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149) .al =
      readByteReg machine .al := rfl

private theorem native_cache_call_segment_frame (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments =
      machine.segments := rfl

/-- The real queue return composes with compiler MOV/CALL in fifteen steps.
The original reserve derives the CALL write bound; the callee gets the actual
ASCII byte, current patched runtime, near-return word and preserved INT10. -/
theorem fullCompile_getToken_keyboard_queue_caller {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
    let cached := fullImageGetTokenKeyboardCached returned
    let called := fullImageGetTokenRawCalled cached target 149
    FullImageGetTokenKeyboardCallerPost image before called world {world with keys := remaining} key target 15 ∧
    FullImageTeletypeStubLoaded called := by
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
  let cached := fullImageGetTokenKeyboardCached returned
  let called := fullImageGetTokenRawCalled cached target 149
  have current : FullImageExecutionPre image semantic returned limit reserve := keyboard.2.2.1
  have returnedIp : returned.ip = BitVec.ofNat 16 (target+4) := keyboard.2.2.2.2.2.2.1
  have native := fullCompile_getToken_native_cache_call compiled current.nativeCode current.codeSegment found returnedIp
  have middle := bios_execution_base_steps native.1 {world with keys := remaining}
  have run : SectorLisp.X86.BiosExecution 15 before called world {world with keys := remaining} [.keyboard key] := by
    simpa using bios_execution_append keyboard.2.1 middle
  have ss : cached.segments .ss = 0x7c0 := by
    change returned.segments .ss = 0x7c0
    rw [current.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have sp : cached.regs .sp = returned.regs .sp := rfl
  have lower := current.room.lower
  have upper := current.room.upper
  have offset : (cached.regs .sp-2).toNat = (returned.regs .sp).toNat-2 := by
    rw [sp]; exact word_decrement_toNat _ 2 (by omega)
  have bound : (cached.regs .sp-2).toNat+1 < 32768 := by rw [offset]; omega
  have runtime : RuntimePatchesLoaded image cached := current.runtimeWrites
  have stored := runtime.fullImage_stack_store compiled ss bound (value := cached.ip+3)
  have memory : called.memory = (storeWord cached .ss (cached.regs .sp-2) (cached.ip+3)).memory := rfl
  have calledRuntime : RuntimePatchesLoaded image called := by
    intro i byte member; rw [memory]; exact stored i byte member
  have loadedStub : FullImageTeletypeStubLoaded cached := (keyboard.2.2.2.2.1).memory_frame (by rfl)
  have stubStore := fullImage_teletype_stub_stack_store loadedStub ss bound (cached.ip+3)
  have stub : FullImageTeletypeStubLoaded called := stubStore.memory_frame memory
  have ax : returned.regs .ax = key.word := keyboard.2.2.2.2.2.1
  have ascii : readByteReg returned .al = key.ascii := by
    change BitVec.ofNat 8 ((returned.regs .ax).toNat/1) = key.ascii
    rw [ax]
    simpa only [Nat.div_one] using bios_key_word_low key
  have character : readByteReg called .al = key.ascii :=
    (native_cache_call_character_frame returned target).trans ascii
  have cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun (native_cache_call_segment_frame returned target) .cs).trans current.codeSegment
  exact ⟨⟨run, calledRuntime, cs, native.2.1, character, native.2.2.2⟩, stub⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_cache_call
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_caller
