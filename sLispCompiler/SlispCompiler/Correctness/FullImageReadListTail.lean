import SlispCompiler.Correctness.FullImageReadExternal291
import SlispCompiler.Correctness.FullImageReaderGuardLive
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 200000
set_option maxRecDepth 16384
/- Real native READ jump after GetToken; aided by Muse Spark and Codex. -/
/-- Successful full assembly places the native READ E9 at8+15 and relocates
it to the actual original GetList close-compare offset291. -/
theorem assemble_nativeRead_list_tail_bytes {source : Image} {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset)))=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels 8=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target+15-layout.codeStart)).take 3=
        ([0xe9]++relativeBytes 291 (target+18)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_readCallHead built
  let target := layout.codeStart+(before.map Asm.size).sum
  have labelShape : items=before++ .label 8 :: (Full.stackGuard++[.call 9,.jump (Full.rawLabel 291)]++after) := by
    simpa [nativeReadCallHead,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  have raw : lookupLabel labels (Full.rawLabel 291)=.ok 291 :=
    assemble_external_lookup (assembled := assembled) nativeRead_external291
  have jumpShape : items=(before++nativeReadHead++[Asm.call 9])++ .jump (Full.rawLabel 291)::after := by
    simpa [nativeReadCallHead,nativeReadHead,List.append_assoc] using shape
  have prefixSize : ((before++nativeReadHead++[Asm.call 9]).map Asm.size).sum=(before.map Asm.size).sum+15 := by
    simp [nativeReadHead,Full.stackGuard,Asm.size,Nat.add_assoc]
  have encoded : encodeAsm labels (layout.codeStart+((before++nativeReadHead++[Asm.call 9]).map Asm.size).sum)
      (.jump (Full.rawLabel 291))=.ok ([0xe9]++relativeBytes 291 (target+18)) := by
    rw [prefixSize]
    simp [encodeAsm,raw,target,Nat.add_assoc]
  have window := assemble_encoded_occurrence_bytes jumpShape encoded assembled
  refine ⟨target,found,by simp [target],?_⟩
  simpa [target,nativeReadHead,Full.stackGuard,Asm.size,relativeBytes,wordBytes,Nat.add_assoc] using window

#print axioms SlispCompiler.Correctness.assemble_nativeRead_list_tail_bytes

def NativeReadListTailCodeProvenance (image : Image) : Prop :=
  ∃ target,lookupLabel image.labels 8=.ok target ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+15-image.layout.codeStart)).take 3=
      ([0xe9]++relativeBytes 291 (target+18)).map (BitVec.ofNat 8)

theorem compileImage_nativeReadListTailCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeReadListTailCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeReadListTailCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeRead_list_tail_bytes]

theorem fullCompile_nativeReadListTailCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeReadListTailCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeReadListTailCode_satisfies source) compiled

#print axioms SlispCompiler.Correctness.fullCompile_nativeReadListTailCode

def fullImageReadListTail (before : State) (target : Nat) : State :=
  RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 ((291+65536-(target+18))%65536))) 3 before

/-- Current native8+15 executes the real E9 to291 with every register,
segment, memory byte, caller word and full resource/queue contract retained. -/
theorem fullCompile_read_list_tail {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 8=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+15)) :
    SectorLisp.X86.BiosExecution 1 before (fullImageReadListTail before target) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReadListTail before target) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReadListTail before target) world cursor ∧
    (fullImageReadListTail before target).ip=291 ∧
    (fullImageReadListTail before target).memory=before.memory ∧
    (fullImageReadListTail before target).segments=before.segments ∧
    (fullImageReadListTail before target).regs=before.regs ∧
    (fullImageReadListTail before target).flags=before.flags := by
  obtain ⟨actual,actualFound,base,window⟩ := fullCompile_nativeReadListTailCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let distance := (291+65536-(target+18))%65536
  have small : distance<65536 := Nat.mod_lt _ (by decide)
  have bytes : distance%256+256*(distance/256%256)=distance := by omega
  have step : RuntimeCore.Step before (fullImageReadListTail before target) :=
    fullImage_literal_three_runtime_step (target := target+15) (instruction := .jumpRelative (BitVec.ofNat 16 distance))
      (b0 := 0xe9) (b1 := distance%256) (b2 := distance/256%256) (by omega)
      (by simpa [relativeBytes,wordBytes,distance] using window) pre.nativeCode pre.codeSegment entry
      (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by intro tail;change some (ArchitectureCore.Instruction.base (RuntimeCore.Instruction.jumpRelative (BitVec.ofNat 16 (distance%256+256*(distance/256%256)))),3)=_;rw [bytes])
  have memory : (fullImageReadListTail before target).memory=before.memory := rfl
  have segments : (fullImageReadListTail before target).segments=before.segments := rfl
  have regs : (fullImageReadListTail before target).regs=before.regs := rfl
  have flags : (fullImageReadListTail before target).flags=before.flags := rfl
  have outPre := pre.scratch_readonly compiled memory segments (congrFun regs .cx)
    (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) (congrArg Flags.direction flags)
  have lengthEq := congrArg List.length window
  simp [relativeBytes,wordBytes] at lengthEq
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+18≤65536 := by omega
  have distanceEq : (BitVec.ofNat 16 ((291+65536-(target+18))%65536) : Word)=
      BitVec.ofNat 16 (291+65536-((target+15)+3)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,Nat.mod_mod,Nat.add_assoc]
  have ip : (fullImageReadListTail before target).ip=291 := by
    change (RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 ((291+65536-(target+18))%65536))) 3 before).ip=_
    rw [distanceEq]
    exact resolvedRuntimePatch_execute_ip before (target+15) 291 (by omega) entry
  exact ⟨bios_execution_base_steps (.succ step (.zero _)) world,outPre,keyboard.memory_frame memory,ip,memory,segments,regs,flags⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_list_tail
