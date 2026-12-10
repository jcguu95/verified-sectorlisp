import SectorLisp.X86.InternCompare
import SectorLisp.X86.SymbolRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- GetToken's scratch buffer can lie in the high heap half of the 16-bit
offset space. It is not a Lisp atom address. Bytes and terminating NUL use DS,
the source segment consumed by Intern's CMPS; a real GetToken proof must also
establish its ES stores correspond to this DS view. -/
structure ScratchTokenRep (st : State) (offset : Nat) (name : List Byte) : Prop where
  bound : offset+name.length < 65536
  nonzero : ∀ byte ∈ name, byte ≠ 0
  bytes : ∀ i (inside : i < name.length),
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))) = name[i]
  terminator : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (offset+name.length))) = 0

/-- Equal represented token/name bytes, including the NUL, derive the actual
CMPS input equality at DS:SI and ES:DI. No match flag or machine output is a
premise. Scratch offsets retain their full 16-bit bounds. -/
theorem intern_token_name_bytes_equal {st : State} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds) : CompareBytesEqual st (name.length+1) := by
  intro i inside
  simp only [source,destination,BitVec.ofNat_add_ofNat,es]
  by_cases body : i < name.length
  · exact (token.bytes i body).trans (candidate.bytes i body).symm
  · have atEnd : i = name.length := by omega
    subst i
    exact token.terminator.trans candidate.terminator.symm

/-- Represented token and candidate spelling supply a real fixed REPE207
execution and its ZF/indices/count post at209, for every admitted one-step
trace and with no I/O events. This is one candidate comparison: preceding
search, first matching record, return and whole Intern/READ remain open. -/
theorem intern_token_compare_execution {st : State} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds)
    (counter : st.regs .cx = BitVec.ofNat 16 (name.length+1))
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 207) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 1 st out ∧
      BiosExecution 1 st out world world [] ∧ InternComparePost st out (name.length+1) ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual →
        BiosExecution 1 st actual world world [] ∧ InternComparePost st actual (name.length+1)) := by
  have bounded : name.length+1 < 65536 := by
    have nameBound := candidate.bound
    omega
  exact intern_compare_matching_execution loaded entry (by omega) bounded forward counter
    (intern_token_name_bytes_equal token candidate source destination es) world

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_token_name_bytes_equal
#print axioms SectorLisp.X86.intern_token_compare_execution
