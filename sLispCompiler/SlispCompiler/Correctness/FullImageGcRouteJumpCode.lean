import SlispCompiler.Correctness.FullImageNativeJumpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_native_relative_bytes (site target : Nat) :
    (([0xe9] ++ relativeBytes target (site+3)).map (BitVec.ofNat 8)) =
      [0xe9,BusAccess.lowByte (BitVec.ofNat 16 (target+65536-(site+3))),
        BusAccess.highByte (BitVec.ofNat 16 (target+65536-(site+3)))] := by
  let n := target+65536-(site+3)
  have low : BitVec.ofNat 8 (n%65536%256) = BitVec.ofNat 8 (n%256) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have high : BitVec.ofNat 8 (n%65536/256%256) = BitVec.ofNat 8 (n/256%256) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  simp only [relativeBytes,wordBytes,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    fullImageWord_ofNat_lowByte,fullImageWord_ofNat_highByte]
  exact congrArg (fun tail : List Byte => (0xe9 : Byte)::tail)
    (by rw [low,high])

theorem fullImage_native_jump_bytes_of_loaded {image : Image} {machine : Machine} {site target : Nat}
    (loaded : NativeGcRelativeJumpLoaded image machine.arch site target)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeJumpBytes machine site (BitVec.ofNat 16 (target+65536-(site+3))) := by
  have eq := fullImage_native_relative_bytes site target
  refine ⟨?_,?_,?_⟩
  all_goals rw [cs]
  · exact loaded 0 _ (by rw [eq]; rfl)
  · exact loaded 1 _ (by rw [eq]; rfl)
  · exact loaded 2 _ (by rw [eq]; rfl)

/-- Exact three-byte subprograms retain the successful assembler relocation
and both compiler-owned runtime destinations. -/
theorem fullCompile_gc_route_jump_slices {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text = .ok image) (found : lookupLabel image.labels 7 = .ok target) :
    ∃ oldTarget freshTarget,
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      image.layout.codeStart ≤ target ∧ target+25 ≤ 65536 ∧
      (image.code.drop (target+16-image.layout.codeStart)).take 3 =
        (([0xe9] ++ relativeBytes (target+22) (target+19)).map (BitVec.ofNat 8)) ∧
      (image.code.drop (target+19-image.layout.codeStart)).take 3 =
        (([0xe9] ++ relativeBytes oldTarget (target+22)).map (BitVec.ofNat 8)) ∧
      (image.code.drop (target+22-image.layout.codeStart)).take 3 =
        (([0xe9] ++ relativeBytes freshTarget (target+25)).map (BitVec.ofNat 8)) := by
  obtain ⟨selected,oldTarget,freshTarget,selectedFound,oldFound,freshFound,baseBound,routeCode⟩ := fullCompile_nativeGcRelocationCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have lengthEq := congrArg List.length routeCode
  simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have skipOffset : target+16-image.layout.codeStart = (target-image.layout.codeStart)+16 := by omega
  have oldOffset : target+19-image.layout.codeStart = (target-image.layout.codeStart)+19 := by omega
  have freshOffset : target+22-image.layout.codeStart = (target-image.layout.codeStart)+22 := by omega
  refine ⟨oldTarget,freshTarget,oldFound,freshFound,baseBound,by omega,?_,?_,?_⟩
  · have selected := congrArg (fun bytes => (bytes.drop 2).take 3) routeCode
    rw [skipOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes] using selected
  · have selected := congrArg (fun bytes => (bytes.drop 5).take 3) routeCode
    rw [oldOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes] using selected
  · have selected := congrArg (fun bytes => (bytes.drop 8).take 3) routeCode
    rw [freshOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes] using selected

end SlispCompiler.Correctness
