import SlispCompiler.Correctness.FullImagePrintNativeTestBiosEvents
import SlispCompiler.Correctness.FullImageNativeJumpResources
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents

/- Actual PRINT sign/skip/cell/atom routing, from compiler-native bytes.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_route_jump_slices {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 10=.ok target) :
    image.layout.codeStart≤target ∧ target+25≤65536 ∧
      (image.code.drop (target+16-image.layout.codeStart)).take 3=
        ([0xe9] ++ relativeBytes (target+22) (target+19)).map (BitVec.ofNat 8) ∧
      (image.code.drop (target+19-image.layout.codeStart)).take 3=
        ([0xe9] ++ relativeBytes 122 (target+22)).map (BitVec.ofNat 8) ∧
      (image.code.drop (target+22-image.layout.codeStart)).take 3=
        ([0xe9] ++ relativeBytes 174 (target+25)).map (BitVec.ofNat 8) := by
  obtain ⟨selected,selectedFound,lower,four,route⟩ := fullCompile_nativePrintFixedRouteCode compiled
  have same : selected=target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
  subst selected
  have lengthEq := congrArg List.length route
  simp [relativeBytes,wordBytes] at lengthEq
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have skipOffset : target+16-image.layout.codeStart=(target-image.layout.codeStart)+16 := by omega
  have cellOffset : target+19-image.layout.codeStart=(target-image.layout.codeStart)+19 := by omega
  have atomOffset : target+22-image.layout.codeStart=(target-image.layout.codeStart)+22 := by omega
  refine ⟨lower,by omega,?_,?_,?_⟩
  · have picked := congrArg (fun bytes : List Byte => (bytes.drop 2).take 3) route
    rw [skipOffset]
    simpa [List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,relativeBytes,wordBytes,
      show target+22+65536-(target+19)=65539 by omega] using picked
  · have picked := congrArg (fun bytes : List Byte => (bytes.drop 5).take 3) route
    rw [cellOffset]
    simpa [List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,relativeBytes,wordBytes] using picked
  · have picked := congrArg (fun bytes : List Byte => (bytes.drop 8).take 3) route
    rw [atomOffset]
    simpa [List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,relativeBytes,wordBytes] using picked

theorem fullCompile_print_route_jumps_loaded {text : String} {image : Image} {target : Nat}
    {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 10=.ok target) :
    target+25≤65536 ∧
      NativeGcRelativeJumpLoaded image st (target+16) (target+22) ∧
      NativeGcRelativeJumpLoaded image st (target+19) 122 ∧
      NativeGcRelativeJumpLoaded image st (target+22) 174 := by
  obtain ⟨lower,bound,skip,cell,atom⟩ := fullCompile_print_route_jump_slices compiled found
  exact ⟨bound,nativeGcRelativeJumpLoaded_of_code (by omega) (by simpa [Nat.add_assoc] using skip) code,
    nativeGcRelativeJumpLoaded_of_code (by omega) (by simpa [Nat.add_assoc] using cell) code,
    nativeGcRelativeJumpLoaded_of_code (by omega) (by simpa [Nat.add_assoc] using atom) code⟩

theorem fullCompile_print_sign_branch_loaded {text : String} {image : Image} {target : Nat}
    {machine : Machine}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10=.ok target) :
    target+16≤65536 ∧ FullImageShortBranchBytes 3 .sign machine (target+14) := by
  obtain ⟨bound,loaded⟩ := fullCompile_print_native_test_code compiled code cs found
  have byte (i : Nat) (inside : i<4) : machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+12+i)))=
      ([0x85,0xf6,0x78,3].map (BitVec.ofNat 8))[i] := loaded i _ (List.getElem?_eq_getElem inside)
  exact ⟨bound,by simpa [FullImageShortBranchBytes,FullImageShortBranchKind.opcode,Nat.add_assoc] using byte 2 (by decide),
    by simpa [Nat.add_assoc] using byte 3 (by decide)⟩

end SlispCompiler.Correctness
