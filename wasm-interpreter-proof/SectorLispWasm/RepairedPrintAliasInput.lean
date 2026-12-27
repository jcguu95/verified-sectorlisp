import SectorLispWasm.ReadKeyRefinement

namespace SectorLisp.WasmBridge.PrintAliasInput
open X86

/-- Exactly the balanced binary A-tree input generator. Structural depth16
    suffices for5000 leaves, so no well-founded accessibility proof is unfolded
    by the concrete input certificate. -/
def treeBytes : Nat → Nat → List Byte
  | 0,_ => [65]
  | depth+1,leaves =>
    if leaves≤1 then [65]
    else [40]++treeBytes depth (leaves/2)++[32]++treeBytes depth (leaves-leaves/2)++[41]

def headerBytes : List Byte :=
  "(ATOM (PRINT (QUOTE EQ)) (QUOTE ".toList.map (fun c=>BitVec.ofNat 8 c.toNat)

def inputBytes : List Byte := headerBytes++treeBytes 16 5000++[41,41,32]
def inputKeys : List BiosKey := inputBytes.map (fun byte=>⟨0,byte⟩)

def Ascii (bytes : List Byte) : Prop := ∀ byte∈bytes,byte.toNat≤127

instance (bytes : List Byte) : Decidable (Ascii bytes) := by
  unfold Ascii
  infer_instance

theorem ascii_append {left right : List Byte} (first : Ascii left) (second : Ascii right) :
    Ascii (left++right) := by
  intro byte member
  rcases List.mem_append.mp member with old | new
  · exact first byte old
  · exact second byte new

private theorem ascii_singleton (byte : Byte) (fits : byte.toNat≤127) : Ascii [byte] := by
  intro other member
  have same : other=byte := List.mem_singleton.mp member
  simpa [same] using fits

/-- Every generated tree is ASCII independently of its shape, depth or leaf
    count. No concrete20000-byte reduction or reader run is required. -/
theorem tree_ascii (depth leaves : Nat) : Ascii (treeBytes depth leaves) := by
  induction depth generalizing leaves with
  | zero => exact ascii_singleton _ (by decide)
  | succ depth ih =>
    by_cases small : leaves≤1
    · simpa only [treeBytes,if_pos small] using ascii_singleton (65:Byte) (by decide)
    · simpa only [treeBytes,if_neg small] using
        ascii_append (ascii_append (ascii_append (ascii_append
          (ascii_singleton (40:Byte) (by decide)) (ih (leaves/2)))
            (ascii_singleton (32:Byte) (by decide))) (ih (leaves-leaves/2)))
              (ascii_singleton (41:Byte) (by decide))

/-- For a positive leaf count supported by the depth, serialization has
    exactly4*leaves-3 bytes. This keeps the full5000-leaf input while avoiding
    materialization of its entire syntax merely to check the resource bound. -/
theorem tree_length (depth leaves : Nat) (positive : 0<leaves) (room : leaves≤2^depth) :
    (treeBytes depth leaves).length=4*leaves-3 := by
  induction depth generalizing leaves with
  | zero =>
    have one : leaves=1 := by simp only [Nat.pow_zero] at room; omega
    subst leaves
    rfl
  | succ depth ih =>
    by_cases small : leaves≤1
    · have one : leaves=1 := by omega
      subst leaves
      simp [treeBytes]
    · have leftPositive : 0<leaves/2 := by omega
      have rightPositive : 0<leaves-leaves/2 := by omega
      have leftRoom : leaves/2≤2^depth := by
        rw [Nat.pow_succ] at room
        omega
      have rightRoom : leaves-leaves/2≤2^depth := by
        rw [Nat.pow_succ] at room
        omega
      rw [treeBytes,if_neg small]
      simp only [List.length_append,List.length_singleton]
      rw [ih _ leftPositive leftRoom,ih _ rightPositive rightRoom]
      omega

theorem header_length : headerBytes.length=32 := by decide +kernel
theorem header_ascii : Ascii headerBytes := by decide +kernel

/-- The exact normalized concrete source supplies20032 keys, by the general
    tree-length theorem rather than a full-input computational expansion. -/
theorem input_length : inputKeys.length=20032 := by
  have tree : (treeBytes 16 5000).length=19997 := tree_length 16 5000 (by decide) (by decide)
  simp only [inputKeys,List.length_map,inputBytes,List.length_append,header_length,tree]
  rfl

theorem input_ascii : Ascii inputBytes := by
  exact ascii_append (ascii_append header_ascii (tree_ascii 16 5000)) (show Ascii ([41,41,32]:List Byte) from by decide +kernel)

/-- All actual source keys have scan0 and ASCII≤127, derived generically
    from their byte construction, with no concrete large-input reduction. -/
theorem input_valid : ∀ key∈inputKeys,key.scan=0 ∧ key.ascii.toNat≤127 := by
  intro key member
  obtain ⟨byte,found,rfl⟩ := List.mem_map.mp member
  exact ⟨rfl,input_ascii byte found⟩

end SectorLisp.WasmBridge.PrintAliasInput
#print axioms SectorLisp.WasmBridge.PrintAliasInput.ascii_append
#print axioms SectorLisp.WasmBridge.PrintAliasInput.tree_ascii
#print axioms SectorLisp.WasmBridge.PrintAliasInput.tree_length
#print axioms SectorLisp.WasmBridge.PrintAliasInput.header_length
#print axioms SectorLisp.WasmBridge.PrintAliasInput.header_ascii
#print axioms SectorLisp.WasmBridge.PrintAliasInput.input_length
#print axioms SectorLisp.WasmBridge.PrintAliasInput.input_ascii
#print axioms SectorLisp.WasmBridge.PrintAliasInput.input_valid
