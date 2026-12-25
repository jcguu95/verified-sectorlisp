import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadAllocationMemory
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def readConsAfterHead : Wasm.Expr := [.setLocal 1,.call 30,.setLocal 2,.getLocal 1,.getLocal 2,.call 12]
def readConsAfterTail : Wasm.Expr := [.setLocal 2,.getLocal 1,.getLocal 2,.call 12]
def readConsArguments : Wasm.Expr := [.getLocal 1,.getLocal 2,.call 12]

/-- Exact original cons continuation, with head before tail and allocation last. -/
theorem read_cons_body_exact : ReadBody.listCons =
    [.const (.int32 31),.call 3,.getLocal 0,.call 29]++readConsAfterHead := by decide +kernel

/-- The already scanned token length is read in the actual head-call argument position. -/
theorem read_cons_head_arguments (s : StoreRecord) (f : Frame) (length : I32)
    (saved : f.locs[0]?=some (.int32 length)) :
    ReduceTuple (s,f,toEList [.getLocal 0,.call 29]) (s,f,[const32 length,.basic (.call 29)]) :=
  reduce_append (Reduce.getLocal saved) [.basic (.call 29)]

/-- The real head-result assignment changes only local1 and prepares the original tail call. -/
theorem read_cons_save_head (s : StoreRecord) (f : Frame) (head : Ptr) (locals : 1<f.locs.length) :
    ReduceTuple (s,f,[const32 (runtimeWord head)]++toEList readConsAfterHead)
      (s,setLocalFrame f 1 (.int32 (runtimeWord head)),[.basic (.call 30)]++toEList readConsAfterTail) := by
  exact reduce_append
      (Reduce.setLocal (s:=s) (f:=f) (i:=1) (v:=.int32 (runtimeWord head))
        (f':=setLocalFrame f 1 (.int32 (runtimeWord head))) rfl locals rfl)
      ([.basic (.call 30)]++toEList readConsAfterTail)

/-- The real tail-result assignment changes only local2, then reads both cons fields in order. -/
theorem read_cons_tail_arguments (s : StoreRecord) (f : Frame) (head tail : Ptr)
    (saved : f.locs[1]?=some (.int32 (runtimeWord head))) (locals : 2<f.locs.length) :
    ReduceTrans (s,f,[const32 (runtimeWord tail)]++toEList readConsAfterTail)
      (s,setLocalFrame f 2 (.int32 (runtimeWord tail)),
        [const32 (runtimeWord head),const32 (runtimeWord tail),.basic (.call 12)]) := by
  let f1:=setLocalFrame f 2 (.int32 (runtimeWord tail))
  have save : ReduceTuple (s,f,[const32 (runtimeWord tail)]++toEList readConsAfterTail)
      (s,f1,toEList readConsArguments) := by
    simpa only [ReduceTuple,readConsAfterTail,readConsArguments,toEList,List.map_cons,List.map_nil,const32,
      List.cons_append,List.nil_append,f1] using reduce_append
        (Reduce.setLocal (s:=s) (f:=f) (i:=2) (v:=.int32 (runtimeWord tail)) (f':=f1) rfl locals rfl)
        (toEList readConsArguments)
  have head1 : f1.locs[1]?=some (.int32 (runtimeWord head)) := by
    simpa only [f1,setLocalFrame_other _ 2 1 _ (by decide)] using saved
  have tail1 : f1.locs[2]?=some (.int32 (runtimeWord tail)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self locals
  have car : ReduceTuple (s,f1,toEList readConsArguments)
      (s,f1,[const32 (runtimeWord head),.basic (.getLocal 2),.basic (.call 12)]) :=
    reduce_append (Reduce.getLocal head1) [.basic (.getLocal 2),.basic (.call 12)]
  have cdr : ReduceTuple (s,f1,[const32 (runtimeWord head),.basic (.getLocal 2),.basic (.call 12)])
      (s,f1,[const32 (runtimeWord head),const32 (runtimeWord tail),.basic (.call 12)]) :=
    reduce_context (Reduce.getLocal tail1) [const32 (runtimeWord head)] [.basic (.call 12)] rfl
  exact .tail (.tail (.tail .refl save) car) cdr

/-- The original non-close comparison executes its empty block and reaches the cons branch. -/
theorem read_list_cons_selection (s : StoreRecord) (f : Frame) (inst : Instance) (m : Memory)
    (scratch : Nat) (token : List X86.Byte) (context : InternContext s inst m scratch)
    (instanceEq : f.inst=inst) (stored : TokenStored m scratch token) (nonempty : token≠[])
    (lengthFits : token.length<4294967296) (address : scratch<4294967296)
    (saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 token.length)))
    (closing : token≠[BitVec.ofNat 8 41]) :
    ReduceTrans (s,f,toEList (ReadBody.listCheck++ReadBody.listCons)) (s,f,toEList ReadBody.listCons) := by
  have selected:=read_token_selection_refines s f m scratch token (BitVec.ofNat 8 41) context.scratchGlobal saved
    (by rw [instanceEq]; exact context.scratchBinding) context.scratchLookup context.scratchValue
    (by rw [instanceEq]; exact context.memoryBinding) context.memoryLookup stored nonempty lengthFits address ReadBody.listNil []
  have check : ReduceTrans (s,f,toEList ReadBody.listCheck) (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [ReadBody.listCheck,closing,ite_false,extendedByte,BitVec.toNat_ofNat,
      BitVec.ofNat_eq_ofNat,show 41%2^8=41 from rfl] using selected
  have empty:=void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
    reduceTrans_append (check.trans empty) (toEList ReadBody.listCons)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_cons_body_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.read_cons_head_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.read_cons_save_head
#print axioms SectorLisp.WasmBridge.RepairedReader.read_cons_tail_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.read_list_cons_selection
