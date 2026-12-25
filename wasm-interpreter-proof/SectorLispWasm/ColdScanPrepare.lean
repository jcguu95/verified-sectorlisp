import SectorLispWasm.ColdScratchMemory
import SectorLispWasm.ScanMemory

namespace SectorLisp.WasmBridge.ColdScanner
open Wasm

def scanPreparedFrame (env : ScanRuntime) (token : List X86.Byte) (pending : X86.Byte) : Frame :=
  if pending.toNat≤32 then scanPendingFrame env (BitVec.ofNat 32 token.length) (extendedByte pending)
  else scanAppendedFrame env (BitVec.ofNat 32 token.length) (extendedByte pending)
def scanPreparedStore (s : StoreRecord) (m : Memory) (scratch : Nat) (token : List X86.Byte) (pending : X86.Byte) : StoreRecord :=
  if pending.toNat≤32 then s else
    scratchAppendStore s m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)
def scanPreparedMemory (m : Memory) (scratch : Nat) (token : List X86.Byte) (pending : X86.Byte) : Memory :=
  if pending.toNat≤32 then m else
    scratchAppendMemory m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending)

/-- The actual whitespace/nonspace append prepares every uniform recursive-state duty,
including finite memory, represented token and exact original locals. No child run is assumed. -/
theorem scan_append_prepared (env : ScanRuntime) (bounds : ScanBounds) (s : StoreRecord) (m : Memory)
    (count fuel : Nat) (steps cache : I32) (pending : X86.Byte) (token : List X86.Byte)
    (state : ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ScanMemory bounds m) (stored : TokenStored m bounds.scratch token) (fits : token.length≤bounds.maxToken) :
    ReduceTrans (s,scanPendingFrame env (BitVec.ofNat 32 token.length) (extendedByte pending),toEList ScanBody.appendCheck)
      (scanPreparedStore s m bounds.scratch token pending,scanPreparedFrame env token pending,[]) ∧
    ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 bounds.scratch)
      (scanPreparedStore s m bounds.scratch token pending) (scanPreparedMemory m bounds.scratch token pending) ∧
    ScanMemory bounds (scanPreparedMemory m bounds.scratch token pending) ∧
    TokenStored (scanPreparedMemory m bounds.scratch token pending) bounds.scratch (X86.appendTokenByte pending token) ∧
    (scanPreparedFrame env token pending).locs[0]?=some (.int32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length)) ∧
    (scanPreparedFrame env token pending).locs[1]?=some (.int32 (extendedByte pending)) ∧
    (scanPreparedFrame env token pending).locs.length=3 ∧ (scanPreparedFrame env token pending).inst=env.inst := by
  let f:=scanPendingFrame env (BitVec.ofNat 32 token.length) (extendedByte pending)
  obtain ⟨savedLength,savedOld,appendedLength,appendedOld,appendedLocals,appendedInst⟩:=
    scan_frame_locals env (BitVec.ofNat 32 token.length) (extendedByte pending)
  have context:=memory.appendContext state f rfl fits
  by_cases space : pending.toNat≤32
  · have run:=scan_append_space s f (extendedByte pending) savedOld (by rw [scanner_byte_nat]; exact space)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [scanPreparedStore,scanPreparedFrame,space,ite_true,f] using run
    · simpa only [scanPreparedStore,scanPreparedMemory,space,ite_true] using state
    · simpa only [scanPreparedMemory,space,ite_true] using memory
    · simpa only [scanPreparedMemory,X86.appendTokenByte,space,ite_true] using stored
    · simpa only [scanPreparedFrame,X86.appendTokenByte,space,ite_true] using savedLength
    · simpa only [scanPreparedFrame,space,ite_true] using savedOld
    · simp [scanPreparedFrame,space,scanPendingFrame,scanFrame,setLocalFrame]
    · simp [scanPreparedFrame,space,scanPendingFrame,scanAppendedFrame,scanFrame,setLocalFrame]
  · have run:=scan_append_nonspace s f m (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 token.length)
      (extendedByte pending) context savedLength savedOld (by simp [f,scanPendingFrame,scanFrame,setLocalFrame])
      (by rw [scanner_byte_nat]; omega)
    have nextState:=state.afterAppend f context
    have nextMemory:=memory.afterAppend token.length (extendedByte pending) fits
    obtain ⟨pages,whole,_⟩:=memory.pages
    have nowrap : bounds.scratch+token.length+1+65535<4294967296 := by have h:=bounds.addressBound; omega
    have nextStored:=scratch_append_token m bounds.scratch token pending pages stored whole nowrap
    have word : BitVec.ofNat 32 token.length+1=BitVec.ofNat 32 (token.length+1) := by
      change BitVec.ofNat 32 token.length+BitVec.ofNat 32 1=_; rw [←BitVec.ofNat_add]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [scanPreparedStore,scanPreparedFrame,space,ite_false,scanAppendedFrame,f] using run
    · simpa only [scanPreparedStore,scanPreparedMemory,space,ite_false] using nextState
    · simpa only [scanPreparedMemory,space,ite_false] using nextMemory
    · simpa only [scanPreparedMemory,X86.appendTokenByte,space,ite_false] using nextStored
    · simpa only [scanPreparedFrame,X86.appendTokenByte,space,ite_false,List.length_append,List.length_cons,List.length_nil,word] using appendedLength
    · simpa only [scanPreparedFrame,space,ite_false] using appendedOld
    · simpa only [scanPreparedFrame,space,ite_false] using appendedLocals
    · simp [scanPreparedFrame,space,scanPendingFrame,scanAppendedFrame,scanFrame,setLocalFrame]

end SectorLisp.WasmBridge.ColdScanner
#print axioms SectorLisp.WasmBridge.ColdScanner.scan_append_prepared
