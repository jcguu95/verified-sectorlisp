import SectorLisp.X86.SymbolRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Every nonempty NUL-delimited record scanned from offset zero in the fixed
image, including records consisting of instruction bytes. These are byte names,
not a claim that the reader has produced every possible atom. -/
inductive InitialSymbol where
  | at0
  | at4
  | at6
  | at9
  | at12
  | at18
  | at23
  | at28
  | at34
  | at38
  | at42
  | at47
  | at50
  | at55
  | at57
  | at67
  | at74
  | at77
  | at84
  | at105
  | at131
  | at145
  | at234
  | at254
  | at333
  | at397
  | at420
  | at427
  | at447
  | at458
  | at463
  deriving DecidableEq, Repr

def initialSymbolOffset : InitialSymbol → Nat
  | .at0 => 0
  | .at4 => 4
  | .at6 => 6
  | .at9 => 9
  | .at12 => 12
  | .at18 => 18
  | .at23 => 23
  | .at28 => 28
  | .at34 => 34
  | .at38 => 38
  | .at42 => 42
  | .at47 => 47
  | .at50 => 50
  | .at55 => 55
  | .at57 => 57
  | .at67 => 67
  | .at74 => 74
  | .at77 => 77
  | .at84 => 84
  | .at105 => 105
  | .at131 => 131
  | .at145 => 145
  | .at234 => 234
  | .at254 => 254
  | .at333 => 333
  | .at397 => 397
  | .at420 => 420
  | .at427 => 427
  | .at447 => 447
  | .at458 => 458
  | .at463 => 463

def initialSymbolName : InitialSymbol → List Byte
  | .at0 => [78,73,76]
  | .at4 => [84]
  | .at6 => [234,55]
  | .at9 => [192,7]
  | .at12 => [81,85,79,84,69]
  | .at18 => [67,79,78,68]
  | .at23 => [82,69,65,68]
  | .at28 => [80,82,73,78,84]
  | .at34 => [67,65,82]
  | .at38 => [67,68,82]
  | .at42 => [67,79,78,83]
  | .at47 => [69,81]
  | .at50 => [65,84,79,77]
  | .at55 => [188]
  | .at57 => [128,14,31,14,7,14,23,187,2]
  | .at67 => [137,225,176,13,232,75]
  | .at74 => [232,105]
  | .at77 => [232,73,1,150,232,86]
  | .at84 => [235,237,137,207,136,208,60,32,118,2,170,150,49,192,205,22,137,197,232,44]
  | .at105 => [60,32,118,235,60,41,118,5,128,250,41,119,226,136,61,150,195,176,40,255,48,139,52,232,36]
  | .at131 => [176,32,94,133,246,120,242,116,5,176,249,232,22]
  | .at145 => [176,46,52,7,180,14,205,16,60,13,116,246,146,195,135,254,133,255,117,5,176,13,232,235,255,133,246,120,204,172,132,192,117,244,195,137,234,232,157,255,60,40,116,99,81,137,253,41,205,69,49,255,94,86,137,233,137,248,56,61,116,12,243,166,116,10,79,49,192,174,117,253,235,234,243,164,89,195,133,255,116,22,255,49,139,5,232,175]
  | .at234 => [95,80,232,240,255,95,135,249,137,13,137,1,141,77,4,151,195,61,50]
  | .at254 => [119,73,139,60,116,107,60,28,116,151,60,23,116,168,60,34,116,113,60,42,114,108,139,48,173,116,215,49,248,117,86,176,4,195,232,51,255,60,41,116,76,232,143,255,80,232,242,255,235,191,57,215,114,197,255,49,139,61,232,245,255,95,80,232,240,255,95,232,172,255,41,240,1,208,195,86,232,41]
  | .at333 => [94,133,192,121,169,151,139,57,87,139,61,133,255,116,56,173,255,49,139,61,139,52,232,138,255,151,146,232,133,255,146,95,235,233,133,255,121,170,49,192,195,137,214,139,60,139,48,175,117,249,60,175,139,5,195,139,57,87,139,53,173,232,12]
  | .at397 => [95,133,192,116,242,255,53,95,139,57,139,5,133,192,116,55,121,215,150,173,61,12]
  | .at420 => [139,60,116,217,61,18]
  | .at427 => [116,217,82,81,80,232,44,255,150,88,232,150,255,144,144,144,144,144,144]
  | .at447 => [210,90,137,206,151,232,105,255,137,215]
  | .at458 => [210,41,241,60]
  | .at463 => [243,164,137,249,90,195,206]

def initialSymbols : List InitialSymbol :=
  [.at0,.at4,.at6,.at9,.at12,.at18,.at23,.at28,.at34,.at38,.at42,.at47,.at50,.at55,.at57,.at67,.at74,.at77,.at84,.at105,.at131,.at145,.at234,.at254,.at333,.at397,.at420,.at427,.at447,.at458,.at463]

def initialSymbolRecords : List (Nat × List Byte) :=
  initialSymbols.map (fun symbol => (initialSymbolOffset symbol, initialSymbolName symbol))

/-- The next record starts immediately after the preceding NUL. -/
def initialSymbolChain (start : Nat) : List (Nat × List Byte) → Nat → Bool
  | [], finish => start == finish
  | (offset, name)::rest, finish =>
      (offset == start) && initialSymbolChain (start + name.length + 1) rest finish

/-- The abstract first-match search used by the planned Intern refinement.
This definition alone does not assert an instruction trace. -/
def firstInitialName (name : List Byte) : List (Nat × List Byte) → Option Nat
  | [] => none
  | (offset, candidate)::rest =>
      if candidate = name then some offset else firstInitialName name rest

/-- All thirty-one records occupy exactly offsets 0 through 470. -/
theorem initial_symbol_chain_exact :
    initialSymbolChain 0 initialSymbolRecords 471 = true := by decide

theorem initial_symbol_count : initialSymbolRecords.length = 31 := by decide

theorem initial_symbol_names_unique :
    (initialSymbolRecords.map Prod.snd).Nodup := by decide

/-- Every represented offset is the first matching record in the initial scan;
uniqueness is not silently assumed from builtin spelling. -/
theorem initial_symbol_first_match (symbol : InitialSymbol) :
    firstInitialName (initialSymbolName symbol) initialSymbolRecords =
      some (initialSymbolOffset symbol) := by
  cases symbol <;> decide

/-- Exact bytes and NUL are obtained from the pinned image, using only the
immutable runtime region. No postcondition about Intern is an input. -/
theorem runtime_initial_symbol_name {st : State}
    (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0)
    (symbol : InitialSymbol) :
    SymbolName st (initialSymbolOffset symbol) (initialSymbolName symbol) := by
  cases symbol <;> exact runtime_symbol_name loaded cs ds
    (by decide) (by decide) (by decide) (by decide)

/-- Offset 471 is writable; its initial zero requires full image loading, which
is deliberately stronger than RuntimeCodeLoaded. -/
theorem image_initial_symbol_empty {st : State}
    (loaded : CodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) :
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 471)) = 0 := by
  apply BitVec.eq_of_toNat_eq
  have sameSegment : st.segments .ds = st.segments .cs := ds.trans cs.symm
  rw [sameSegment]
  exact (loaded 471 (by decide)).trans (by decide)

theorem initial_builtin_first_match (symbol : BuiltinSymbol) :
    firstInitialName (builtinSymbolName symbol) initialSymbolRecords =
      some (builtinSymbolOffset symbol) := by
  cases symbol <;> decide


/-- Offset lookup keeps the concrete address, independently of name equality. -/
def lookupInitialOffset (offset : Nat) : List (Nat × List Byte) → Option (List Byte)
  | [] => none
  | (candidate, name)::rest =>
      if candidate = offset then some name else lookupInitialOffset offset rest

def initialSymbolNames : SymbolNames :=
  fun offset => lookupInitialOffset offset initialSymbolRecords

theorem lookup_initial_offset_member {offset : Nat} {name : List Byte}
    {records : List (Nat × List Byte)}
    (found : lookupInitialOffset offset records = some name) :
    (offset, name) ∈ records := by
  revert found
  induction records with
  | nil =>
      intro found
      simp [lookupInitialOffset] at found
  | cons entry rest ih =>
      intro found
      rcases entry with ⟨candidate, entryName⟩
      by_cases same : candidate = offset
      · simp only [lookupInitialOffset, if_pos same] at found
        have sameName : entryName = name := Option.some.inj found
        subst candidate
        subst entryName
        exact List.mem_cons_self
      · simp only [lookupInitialOffset, if_neg same] at found
        exact List.mem_cons_of_mem _ (ih found)

theorem initial_symbol_frontier_bound (symbol : InitialSymbol) :
    initialSymbolOffset symbol + (initialSymbolName symbol).length < 471 := by
  cases symbol <;> decide

/-- The complete concrete descriptor list supplies the existing name-table
representation used by GC byte-frame transport. -/
theorem runtime_initial_symbol_table {st : State}
    (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) :
    SymbolTableRep st initialSymbolNames 471 := by
  intro offset name found
  have member : (offset, name) ∈ initialSymbolRecords :=
    lookup_initial_offset_member found
  rcases List.mem_map.mp member with ⟨symbol, _, entry⟩
  have offsetEq := congrArg Prod.fst entry
  have nameEq := congrArg Prod.snd entry
  change initialSymbolOffset symbol = offset at offsetEq
  change initialSymbolName symbol = name at nameEq
  rw [← offsetEq, ← nameEq]
  exact ⟨initial_symbol_frontier_bound symbol,
    runtime_initial_symbol_name loaded cs ds symbol⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.initial_symbol_chain_exact
#print axioms SectorLisp.X86.initial_symbol_count
#print axioms SectorLisp.X86.initial_symbol_names_unique
#print axioms SectorLisp.X86.initial_symbol_first_match
#print axioms SectorLisp.X86.runtime_initial_symbol_name
#print axioms SectorLisp.X86.image_initial_symbol_empty
#print axioms SectorLisp.X86.initial_builtin_first_match

#print axioms SectorLisp.X86.lookup_initial_offset_member
#print axioms SectorLisp.X86.initial_symbol_frontier_bound
#print axioms SectorLisp.X86.runtime_initial_symbol_table
