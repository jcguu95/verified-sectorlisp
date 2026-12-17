import SlispCompiler.Correctness.RuntimePatchBounds

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Exact payload used by every resolved full-runtime near-jump patch. -/
def resolvedRuntimePatchBytes (offset length target : Nat) : List Nat :=
  [0xe9] ++ relativeBytes target (offset+3) ++
    List.replicate (length-3) 0x90

theorem resolvedRuntimePatchBytes_length (offset length target : Nat) :
    (resolvedRuntimePatchBytes offset length target).length =
      3+(length-3) := by
  simp [resolvedRuntimePatchBytes,relativeBytes,wordBytes]
  omega

/-- Pointwise certificate for any selected patch in a successful patch list.
    Earlier patches may be arbitrary; later patches need only avoid the selected
    output byte. -/
theorem patchRuntime_selected_getElem?
    {labels : List (Nat × Nat)}
    {beforePatches afterPatches : List (Nat × Nat × Nat)}
    {runtime output : Array Nat} {offset length label target index : Nat}
    (patched : Full.patchRuntime labels
      (beforePatches ++ (offset,length,label)::afterPatches) runtime = .ok output)
    (found : lookupLabel labels label = .ok target)
    (indexBound : index < (resolvedRuntimePatchBytes offset length target).length)
    (writeBound : offset+index < runtime.size)
    (laterSeparate : ∀ tailOffset tailLength tailLabel,
      (tailOffset,tailLength,tailLabel) ∈ afterPatches →
      offset+index < tailOffset ∨
        tailOffset+(3+(tailLength-3)) ≤ offset+index) :
    output[offset+index]? =
      (resolvedRuntimePatchBytes offset length target)[index]? := by
  induction beforePatches generalizing runtime with
  | nil =>
    simp only [List.nil_append] at patched
    rw [Full.patchRuntime,found] at patched
    let selected := Full.patchRuntimeBytes runtime offset
      (resolvedRuntimePatchBytes offset length target)
    have selectedPoint : selected[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]? := by
      exact patchRuntimeBytes_getElem? indexBound writeBound
    have tailFrame : output[offset+index]? = selected[offset+index]? := by
      apply patchRuntime_getElem?_frame patched
      exact laterSeparate
    exact tailFrame.trans selectedPoint
  | cons head earlier ih =>
    rcases head with ⟨headOffset,headLength,headLabel⟩
    simp only [List.cons_append] at patched
    cases headFound : lookupLabel labels headLabel with
    | error failure =>
      rw [Full.patchRuntime,headFound] at patched
      cases patched
    | ok headTarget =>
      rw [Full.patchRuntime,headFound] at patched
      apply ih patched
      · rw [patchRuntimeBytes_size]
        exact writeBound

private theorem buildRuntime_patch_getElem?_of_split
    {labels : List (Nat × Nat)} {runtime : Array Nat}
    {beforePatches afterPatches : List (Nat × Nat × Nat)}
    {offset length label target index : Nat}
    (patches :
      [(409,6,4),(240,6,6),(304,4,7),(288,3,8),
        (86,4,9),(170,4,10),(189,3,12)] =
      beforePatches ++ (offset,length,label)::afterPatches)
    (found : lookupLabel labels label = .ok target)
    (built : Full.buildRuntime labels = .ok runtime)
    (indexBound : index < 3+(length-3))
    (writeBound : offset+index < 471)
    (laterSeparate : ∀ tailOffset tailLength tailLabel,
      (tailOffset,tailLength,tailLabel) ∈ afterPatches →
      offset+index < tailOffset ∨
        tailOffset+(3+(tailLength-3)) ≤ offset+index) :
    runtime[offset+index]? =
      (resolvedRuntimePatchBytes offset length target)[index]? := by
  unfold Full.buildRuntime at built
  rw [patches] at built
  apply patchRuntime_selected_getElem? built found
  · rw [resolvedRuntimePatchBytes_length]
    exact indexBound
  · rw [binaryRuntime_size]
    exact writeBound
  · exact laterSeparate

theorem buildRuntime_consPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 6 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 6) :
    runtime[240+index]? = (resolvedRuntimePatchBytes 240 6 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4)])
    (afterPatches := [(304,4,7),(288,3,8),(86,4,9),(170,4,10),(189,3,12)])
    (offset := 240) (length := 6) (label := 6) rfl found built
  · simpa using indexBound
  · omega
  · intro tailOffset tailLength tailLabel member
    simp only [List.mem_cons] at member
    rcases member with h|h|h|h|h
    all_goals simp_all
    all_goals omega

theorem buildRuntime_gcPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 7 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 4) :
    runtime[304+index]? = (resolvedRuntimePatchBytes 304 4 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4),(240,6,6)])
    (afterPatches := [(288,3,8),(86,4,9),(170,4,10),(189,3,12)])
    (offset := 304) (length := 4) (label := 7) rfl found built
  · simpa using indexBound
  · omega
  · intro tailOffset tailLength tailLabel member
    simp only [List.mem_cons] at member
    rcases member with h|h|h|h
    all_goals simp_all
    all_goals omega

theorem buildRuntime_readPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 8 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 3) :
    runtime[288+index]? = (resolvedRuntimePatchBytes 288 3 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4),(240,6,6),(304,4,7)])
    (afterPatches := [(86,4,9),(170,4,10),(189,3,12)])
    (offset := 288) (length := 3) (label := 8) rfl found built
  · simpa using indexBound
  · omega
  · intro tailOffset tailLength tailLabel member
    simp only [List.mem_cons] at member
    rcases member with h|h|h
    all_goals simp_all
    all_goals omega

theorem buildRuntime_getTokenPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 9 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 4) :
    runtime[86+index]? = (resolvedRuntimePatchBytes 86 4 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4),(240,6,6),(304,4,7),(288,3,8)])
    (afterPatches := [(170,4,10),(189,3,12)])
    (offset := 86) (length := 4) (label := 9) rfl found built
  · simpa using indexBound
  · omega
  · intro tailOffset tailLength tailLabel member
    simp only [List.mem_cons] at member
    rcases member with h|h
    all_goals simp_all
    all_goals omega

theorem buildRuntime_printPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 10 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 4) :
    runtime[170+index]? = (resolvedRuntimePatchBytes 170 4 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4),(240,6,6),(304,4,7),(288,3,8),(86,4,9)])
    (afterPatches := [(189,3,12)])
    (offset := 170) (length := 4) (label := 10) rfl found built
  · simpa using indexBound
  · omega
  · intro tailOffset tailLength tailLabel member
    simp only [List.mem_cons] at member
    rcases member with h|h
    all_goals simp_all
    all_goals omega

theorem buildRuntime_internPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (found : lookupLabel labels 12 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime) (indexBound : index < 3) :
    runtime[189+index]? = (resolvedRuntimePatchBytes 189 3 target)[index]? := by
  apply buildRuntime_patch_getElem?_of_split
    (beforePatches := [(409,6,4),(240,6,6),(304,4,7),(288,3,8),
      (86,4,9),(170,4,10)])
    (afterPatches := [])
    (offset := 189) (length := 3) (label := 12) rfl found built
  · simpa using indexBound
  · omega
  · simp

/-- The consumed three-byte prefix of every resolved runtime patch decodes as
    a near jump; patch padding is deliberately absent from this certificate. -/
theorem resolvedRuntimePatch_prefix_decode (offset target : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      ([0xe9] ++ relativeBytes target (offset+3) ++ suffix) =
      some (.base (.jumpRelative
        (BitVec.ofNat 16 (target+65536-(offset+3)))),3) := by
  let displacement := (target+65536-(offset+3)) % 65536
  have assembled : BitVec.ofNat 16
      (displacement % 256 + 256 * (displacement / 256 % 256)) =
      BitVec.ofNat 16 (target+65536-(offset+3)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0xe9::displacement%256::displacement/256%256::suffix) = none := by rfl
  unfold relativeBytes
  change ArchitectureCore.decode
      (0xe9::displacement%256::displacement/256%256::suffix) = _
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone,assembled]

/-- Executing the decoded three-byte near jump lands at its resolved label,
    modulo the 16-bit instruction pointer. -/
theorem resolvedRuntimePatch_execute_ip (machine : State) (offset target : Nat)
    (offsetBound : offset+3 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 offset) :
    (RuntimeCore.execute false
      (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))) 3
      machine).ip = BitVec.ofNat 16 target := by
  simp [RuntimeCore.execute,setIp,ip,BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.patchRuntime_selected_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_consPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_gcPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_readPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_getTokenPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_printPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_internPatch_getElem?
#print axioms SlispCompiler.Correctness.resolvedRuntimePatch_prefix_decode
#print axioms SlispCompiler.Correctness.resolvedRuntimePatch_execute_ip
