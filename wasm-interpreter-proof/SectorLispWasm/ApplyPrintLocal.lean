import SectorLispWasm.ApplyPrintDispatch

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def applyPrintInit : Wasm.Expr := [.const (.int32 28),.getLocal 2,.const (.int32 65535),
  .binop .i32 (.i .and),.const (.int32 16),.binop .i32 (.i .shl),.binop .i32 (.i .or),.setLocal 9]
def applyPrintCR : Wasm.Expr := [.getLocal 9,.const (.int32 13),.call 32,.setLocal 9]
def applyPrintMarker : Wasm.Expr := [.getLocal 1,.testop .i32 .eqz,.if_ (.result none) applyPrintCR []]
def applyPrintFinish : Wasm.Expr := [.getLocal 6,.getLocal 9,.call 34,.const (.int32 65535),
  .binop .i32 (.i .and),.call 8,.return_]

/-- Exact original local fragments, including the final explicit native return. -/
theorem apply_print_local_split : EvalCallBody.print=[.const (.int32 17),.call 3]++
    applyPrintInit++applyPrintMarker++applyPrintFinish := rfl

/-- Execute all actual mask/shift/or operations and save the packed original AX/DX.
Environment narrowing is proved for every pointer, without a heap-window premise. -/
theorem apply_print_local_init (s : StoreRecord) (f : Frame) (environment : Ptr)
    (saved : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length) :
    ReduceTrans (s,f,toEList applyPrintInit)
      (s,setLocalFrame f 9 (.int32 (registerWord ⟨28,X86.encodePtr environment⟩)),[]) := by
  let p:=runtimeWord environment
  let mask : AdministrativeInstruction:=.basic (.binop .i32 (.i .and))
  let shift : AdministrativeInstruction:=.basic (.binop .i32 (.i .shl))
  let join : AdministrativeInstruction:=.basic (.binop .i32 (.i .or))
  let save : AdministrativeInstruction:=.basic (.setLocal 9)
  have read : ReduceTuple (s,f,toEList applyPrintInit)
      (s,f,[const32 28,const32 p,const32 65535,mask,const32 16,shift,join,save]) :=
    reduce_context (Reduce.getLocal saved) [const32 28] [const32 65535,mask,const32 16,shift,join,save] rfl
  have masked : ReduceTuple (s,f,[const32 28,const32 p,const32 65535,mask,const32 16,shift,join,save])
      (s,f,[const32 28,const32 (p &&& 65535),const32 16,shift,join,save]) :=
    reduce_context (Reduce.simple (.binopSuccess rfl rfl rfl rfl)) [const32 28] [const32 16,shift,join,save] rfl
  have shifted : ReduceTuple (s,f,[const32 28,const32 (p &&& 65535),const32 16,shift,join,save])
      (s,f,[const32 28,const32 ((p &&& 65535) <<< (16:I32)),join,save]) :=
    reduce_context (shl16_step s f (p &&& 65535)) [const32 28] [join,save] rfl
  have joined : ReduceTuple (s,f,[const32 28,const32 ((p &&& 65535) <<< (16:I32)),join,save])
      (s,f,[const32 (registerWord ⟨28,X86.encodePtr environment⟩),save]) := by
    have step:=reduce_append (or_step s f 28 ((p &&& 65535) <<< (16:I32))) [save]
    rw [show (28:I32) ||| ((p &&& 65535) <<< (16:I32))=registerWord ⟨28,X86.encodePtr environment⟩ from
      print_initial_registers environment] at step
    exact step
  have stored : ReduceTuple (s,f,[const32 (registerWord ⟨28,X86.encodePtr environment⟩),save])
      (s,setLocalFrame f 9 (.int32 (registerWord ⟨28,X86.encodePtr environment⟩)),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail (.tail .refl read) masked) shifted) joined) stored

/-- The actual optional CR call returns and updates local9 with its original register
result. Both output bytes and ordered events come from the complete native32 proof. -/
theorem apply_print_local_cr (env : ListRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (registers : AssemblyPrinter.PrintRegisters)
    (saved : f.locs[9]?=some (.int32 (registerWord registers))) (locals : 9<f.locs.length)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(characterBytes (extendedByte 13)).length≤262144)
    (eventRoom : w.events.length+(characterBytes (extendedByte 13)).length≤524288) :
    ∃ actions, BrowserRun b actions ⟨s,f,toEList applyPrintCR,w⟩
      ⟨s,setLocalFrame f 9 (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13))),[],
        characterWorld w (extendedByte 13)⟩ := by
  have read : ReduceTuple (s,f,toEList applyPrintCR)
      (s,f,[const32 (registerWord registers),const32 13,.basic (.call 32),.basic (.setLocal 9)]) :=
    reduce_append (Reduce.getLocal saved) [const32 13,.basic (.call 32),.basic (.setLocal 9)]
  obtain ⟨actions,put⟩:=put_correct env.toPutRuntime b s f w (registerWord registers) (extendedByte 13)
    instanceEq funcs noMutations outputRoom eventRoom
  rw [put_registers_refine] at put
  have stored : ReduceTuple
      (s,f,[const32 (registerWord (AssemblyPrinter.putCharacter registers 13)),.basic (.setLocal 9)])
      (s,setLocalFrame f 9 (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13))),[]) :=
    Reduce.setLocal rfl locals rfl
  exact ⟨_,BrowserRun.tail (browser_run_trans (.tail (.refl _) (.internal read))
    (browser_run_append put [.basic (.setLocal 9)])) (.internal stored)⟩

/-- Reading the two actual saved locals produces exactly the object34 call. -/
theorem apply_print_object_load (s : StoreRecord) (f : Frame) (first : Ptr)
    (registers : AssemblyPrinter.PrintRegisters)
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedRegisters : f.locs[9]?=some (.int32 (registerWord registers))) :
    ReduceTrans (s,f,toEList [.getLocal 6,.getLocal 9,.call 34]) (s,f,objectPrintCode first registers) := by
  have firstRead : ReduceTuple (s,f,toEList [.getLocal 6,.getLocal 9,.call 34])
      (s,f,[const32 (runtimeWord first),.basic (.getLocal 9),.basic (.call 34)]) :=
    reduce_append (Reduce.getLocal savedFirst) [.basic (.getLocal 9),.basic (.call 34)]
  have registerRead : ReduceTuple (s,f,[const32 (runtimeWord first),.basic (.getLocal 9),.basic (.call 34)])
      (s,f,objectPrintCode first registers) :=
    reduce_context (Reduce.getLocal savedRegisters) [const32 (runtimeWord first)] [.basic (.call 34)] rfl
  exact .tail (.tail .refl firstRead) registerRead

/-- The actual NIL marker path executes the full CR call, then exits its void block.
This is a constructed execution, not an assumed PRINT child or post-state. -/
theorem apply_print_marker_nil (env : ListRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (registers : AssemblyPrinter.PrintRegisters)
    (savedArguments : f.locs[1]?=some (.int32 0))
    (savedRegisters : f.locs[9]?=some (.int32 (registerWord registers))) (locals : 9<f.locs.length)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(characterBytes (extendedByte 13)).length≤262144)
    (eventRoom : w.events.length+(characterBytes (extendedByte 13)).length≤524288) :
    ∃ actions, BrowserRun b actions ⟨s,f,toEList applyPrintMarker,w⟩
      ⟨s,setLocalFrame f 9 (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13))),[],
        characterWorld w (extendedByte 13)⟩ := by
  have select : ReduceTrans (s,f,toEList applyPrintMarker)
      (s,f,[.basic (.block (.result none) applyPrintCR)]) := by
    simpa only [applyPrintMarker,show (0:I32)=BitVec.ofNat 32 0 from rfl,ite_true] using local_zero_if s f 1 0 applyPrintCR [] savedArguments
  obtain ⟨selectActions,selection,_⟩:=browser_run_of_reduceTrans select b w
  obtain ⟨putActions,put⟩:=apply_print_local_cr env b s f w registers savedRegisters locals instanceEq funcs
    noMutations outputRoom eventRoom
  exact ⟨_,browser_run_trans selection (browser_void_block put)⟩

/-- For every encodable non-NIL pointer the original eqz/if executes the empty branch.
The zero/nonzero condition is derived from the source pointer, not supplied as an oracle. -/
theorem apply_print_marker_nonempty (s : StoreRecord) (f : Frame) (arguments : Ptr)
    (saved : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (encoded : Encodable arguments) (different : arguments≠.atom 0) :
    ReduceTrans (s,f,toEList applyPrintMarker) (s,f,[]) := by
  have nonzero : runtimeWord arguments≠(0:I32) := by
    intro zero
    exact different (runtimeWord_injective encoded (by change 0<32768; decide) zero)
  change runtimeWord arguments≠BitVec.ofNat 32 0 at nonzero
  have selected : ReduceTrans (s,f,toEList applyPrintMarker) (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [applyPrintMarker,nonzero,ite_false] using local_zero_if s f 1 (runtimeWord arguments) applyPrintCR [] saved
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))


def applyPrintOutput : Wasm.Expr := applyPrintMarker++[.getLocal 6,.getLocal 9,.call 34]

/-- Every finite original PrintArguments derivation constructs the complete ACTUAL
local marker/CR/object34 path. The CR return is saved in local9, first is read from
local6, all recursive object/list children come from source-cost induction, and the
complete printer state, store frame and ordered observations are retained. -/
theorem apply_print_local_arguments (env : ListRuntime) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : PrintMemory semantic names m) (arguments first : Ptr)
    (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest) (cost : Nat)
    (source : PrintArgumentsCost browserPrintContext semantic names arguments first registers out requests cost)
    (encoded : Encodable arguments) (fuel : Nat) (steps : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : ListRuntimeState env semantic.data.next fuel steps s m) (instanceEq : f.inst=env.inst)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedRegisters : f.locs[9]?=some (.int32 (registerWord registers))) (locals : 9<f.locs.length)
    (enough : cost≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+requests.length≤262144)
    (eventRoom : w.events.length+requests.length≤524288) :
    ∃ actions s' f' w', BrowserRun b actions ⟨s,f,toEList applyPrintOutput,w⟩
      ⟨s',f',[const32 (registerWord out)],w'⟩ ∧ f'.inst=env.inst ∧
      ListRuntimeState env semantic.data.next (fuel-cost) (steps+BitVec.ofNat 32 cost) s' m ∧
      PrintEffects w w' requests ∧ PrintStoreFrame s s' := by
  cases source with
  | nonempty different child =>
    have selected:=apply_print_marker_nonempty s f arguments savedArguments encoded different
    obtain ⟨selectActions,selection,_⟩:=browser_run_of_reduceTrans selected b w
    have loaded:=apply_print_object_load s f first registers savedFirst savedRegisters
    obtain ⟨loadActions,load,_⟩:=browser_run_of_reduceTrans loaded b w
    obtain ⟨childActions,s',w',run,final,effects,frame⟩:=
      (print_object_cost_simulation env b semantic names m memory first registers out requests child).2
        fuel steps s f w state instanceEq enough noMutations outputRoom eventRoom
    have prepared:=browser_run_trans
      (browser_run_append selection (toEList [.getLocal 6,.getLocal 9,.call 34])) load
    have prepared' : BrowserRun b (selectActions++loadActions)
        ⟨s,f,toEList applyPrintOutput,w⟩ ⟨s,f,objectPrintCode first registers,w⟩ := by
      simpa only [applyPrintOutput,toEList,List.map_append,appendBrowserConfig,List.nil_append] using prepared
    exact ⟨_,s',f,w',browser_run_trans prepared' run,instanceEq,final,effects,frame⟩
  | @empty first registers out requests cost child =>
    let f9:=setLocalFrame f 9 (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13)))
    let w1:=characterWorld w (extendedByte 13)
    have before:=PrintEffects.character w 13
    simp only [List.length_append] at outputRoom eventRoom
    obtain ⟨markerActions,marker⟩:=apply_print_marker_nil env b s f w registers
      (by simpa only [runtimeWord,SlispCompiler.pointerWord,show BitVec.ofNat 32 0=(0:I32) from rfl] using savedArguments)
      savedRegisters locals instanceEq state.funcs noMutations
      (by rw [character_request_bytes,List.length_map]; omega)
      (by rw [character_request_bytes,List.length_map]; omega)
    have savedFirst9 : f9.locs[6]?=some (.int32 (runtimeWord first)) := by
      rw [setLocalFrame_other f 9 6 _ (by decide)]; exact savedFirst
    have savedRegisters9 : f9.locs[9]?=some (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13))) :=
      by simp [f9,setLocalFrame,locals]
    have instance9 : f9.inst=env.inst := instanceEq
    have loaded:=apply_print_object_load s f9 first (AssemblyPrinter.putCharacter registers 13) savedFirst9 savedRegisters9
    obtain ⟨loadActions,load,_⟩:=browser_run_of_reduceTrans loaded b w1
    obtain ⟨childActions,s',w',run,final,effects,frame⟩:=
      (print_object_cost_simulation env b semantic names m memory first
        (AssemblyPrinter.putCharacter registers 13) out requests child).2
        fuel steps s f9 w1 state instance9 enough (before.mutations.trans noMutations)
        (by rw [before.output_length]; omega) (by rw [before.events_length]; omega)
    have prepared:=browser_run_trans
      (browser_run_append marker (toEList [.getLocal 6,.getLocal 9,.call 34])) load
    have prepared' : BrowserRun b (markerActions++loadActions)
        ⟨s,f,toEList applyPrintOutput,w⟩
        ⟨s,f9,objectPrintCode first (AssemblyPrinter.putCharacter registers 13),w1⟩ := by
      simpa only [applyPrintOutput,toEList,List.map_append,appendBrowserConfig,List.nil_append,f9,w1] using prepared
    exact ⟨_,s',f9,w',browser_run_trans prepared' run,instance9,final,before.trans effects,frame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_print_local_split
#print axioms SectorLisp.WasmBridge.apply_print_local_init
#print axioms SectorLisp.WasmBridge.apply_print_local_cr
#print axioms SectorLisp.WasmBridge.apply_print_object_load
#print axioms SectorLisp.WasmBridge.apply_print_marker_nil
#print axioms SectorLisp.WasmBridge.apply_print_marker_nonempty

#print axioms SectorLisp.WasmBridge.apply_print_local_arguments
