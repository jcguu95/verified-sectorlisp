import SectorLisp.X86.GetTokenStore
import SectorLisp.X86.InternTokenCompare

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A token under construction has represented nonzero bytes, but no NUL
claim. The real termination store must establish ScratchTokenRep separately. -/
structure TokenPrefixRep (st : State) (scratch : Nat) (token : List Byte) : Prop where
  bound : scratch+token.length<65536
  nonzero : ∀ byte ∈ token, byte ≠ 0
  bytes : ∀ i (inside : i<token.length),
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i)))=token[i]

/-- At the actual prefix end, STOSB appends its real nonzero AL byte,
preserving every earlier byte. It does not invent a terminating NUL. -/
theorem get_token_store_prefix {st : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep st scratch token)
    (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (room : scratch+token.length+1<65536) (nonzero : readByteReg st .al ≠ 0) :
    TokenPrefixRep (getTokenStore st) scratch (token++[readByteReg st .al]) := by
  refine ⟨by simp only [List.length_append,List.length_singleton]; omega,?_,?_⟩
  · intro byte member
    rcases List.mem_append.mp member with old | fresh
    · exact rep.nonzero byte old
    · have same : byte=readByteReg st .al := by simpa using fresh
      simpa only [same] using nonzero
  · intro i inside
    have indexBound : i<token.length+1 := by simpa only [List.length_append,List.length_singleton] using inside
    by_cases old : i<token.length
    · have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
        rw [ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      have target : (physical (st.segments .es) (st.regs .di)).toNat=31744+scratch+token.length := by
        rw [es,destination,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      have apart : physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i)) ≠ physical (st.segments .es) (st.regs .di) := by
        intro equal
        have numeric := congrArg BitVec.toNat equal
        rw [point,target] at numeric
        omega
      have frame := get_token_store_byte_frame apart
      have copied : (getTokenStore st).memory (physical ((getTokenStore st).segments .ds) (BitVec.ofNat 16 (scratch+i)))=token[i] :=
        frame.trans (rep.bytes i old)
      simpa only [List.getElem_append,if_pos old] using copied
    · have last : i=token.length := by omega
      subst i
      have wrote : (getTokenStore st).memory (physical ((getTokenStore st).segments .ds) (BitVec.ofNat 16 (scratch+token.length)))=readByteReg st .al := by
        change (storeByte st.memory (physical (st.segments .es) (st.regs .di)) (readByteReg st .al))
          (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+token.length)))=_
        rw [destination,ds,es]
        simp only [storeByte,if_pos rfl]
      simpa [List.getElem_append] using wrote

/-- Adding an independently proved real terminating byte converts the
construction invariant into Intern's full token representation. -/
theorem token_prefix_terminated {st : State} {scratch : Nat} {token : List Byte}
    (prefixRep : TokenPrefixRep st scratch token)
    (terminator : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+token.length)))=0) :
    ScratchTokenRep st scratch token :=
  ⟨prefixRep.bound,prefixRep.nonzero,prefixRep.bytes,terminator⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_store_prefix
#print axioms SectorLisp.X86.token_prefix_terminated
