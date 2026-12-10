import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Real pinned GetList instruction sites, including its shared xCons
head restore and NIL return. Recursive READ/GetList calls remain actual CPU
calls, not semantic operations encoded as successful instructions. -/
inductive GetListSite where
  | tokenCall | closeCompare | closeBranch | objectCall | saveHead
  | tailCall | join | restoreHead | nilValue | nilReturn
  deriving DecidableEq, Repr

def getListSiteOffset : GetListSite → Nat
  | .tokenCall => 288 | .closeCompare => 291 | .closeBranch => 293
  | .objectCall => 295 | .saveHead => 298 | .tailCall => 299
  | .join => 302 | .restoreHead => 239 | .nilValue => 371 | .nilReturn => 373

def getListSiteLength : GetListSite → Nat
  | .tokenCall | .objectCall | .tailCall => 3
  | .saveHead | .restoreHead | .nilReturn => 1
  | _ => 2

def getListSiteInstruction : GetListSite → RuntimeCore.Instruction
  | .tokenCall => .base (.base (.core (.callRelative (BitVec.ofNat 16 65331))))
  | .closeCompare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 41)))))
  | .closeBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 76))))
  | .objectCall => .base (.base (.core (.callRelative (BitVec.ofNat 16 65423))))
  | .saveHead => .base (.base (.core (.push (.reg .ax))))
  | .tailCall => .base (.base (.core (.callRelative (BitVec.ofNat 16 65522))))
  | .join => .jumpRelative (signedByte 191)
  | .restoreHead => .base (.base (.core (.pop .di)))
  | .nilValue => .base (.xorWord .ax .ax)
  | .nilReturn => .base (.base (.core .ret))

/-- Exact consumed-byte decoding is independent of writable lookahead. -/
theorem get_list_site_certificate (site : GetListSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (getListSiteLength site)).map
      (fun i => binaryByte (getListSiteOffset site+i))++suffix)=
      some (getListSiteInstruction site,getListSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem get_list_site_step {st : State} (code : RuntimeCodeLoaded st) (site : GetListSite)
    (entry : st.ip=BitVec.ofNat 16 (getListSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st=
      some (RuntimeCore.execute auxiliary (getListSiteInstruction site) (getListSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window code (getListSiteOffset site) (getListSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact get_list_site_certificate site

theorem get_list_site_decode {st : State} (code : RuntimeCodeLoaded st) (site : GetListSite)
    (entry : st.ip=BitVec.ofNat 16 (getListSiteOffset site)) :
    RuntimeCore.decode (fetch st)=some (getListSiteInstruction site,getListSiteLength site) := by
  have consumed := fetch_runtime_prefix code (getListSiteOffset site) (getListSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := get_list_site_certificate site ((fetch st).drop (getListSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  exact decoded

/-- An arbitrary admitted step supplies its actual undefined XOR AF. -/
theorem get_list_site_actual {st out : State} (code : RuntimeCodeLoaded st) (site : GetListSite)
    (entry : st.ip=BitVec.ofNat 16 (getListSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary (getListSiteInstruction site) (getListSiteLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict (get_list_site_decode code site entry) actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (get_list_site_step code site entry auxiliary))⟩

/-- Keep the SAME first-return tail when consuming a real GetList CPU step.
The endpoint and semantic parse result are not assumed by this inversion. -/
theorem get_list_until_cpu_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : GetListSite)
    (entry : st.ip=BitVec.ofNat 16 (getListSiteOffset site)) (nonempty : count≠0)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (getListSiteInstruction site) (getListSiteLength site) st)
        out world after events := by
  obtain ⟨remaining,middle,cost,active,first,tail⟩ :=
    bios_until_cpu_head (get_list_site_decode code site entry) nonempty run
  obtain ⟨auxiliary,same⟩ := get_list_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_site_certificate
#print axioms SectorLisp.X86.get_list_site_step
#print axioms SectorLisp.X86.get_list_site_decode
#print axioms SectorLisp.X86.get_list_site_actual
#print axioms SectorLisp.X86.get_list_until_cpu_head
