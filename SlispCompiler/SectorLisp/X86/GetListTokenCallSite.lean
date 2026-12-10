import SectorLisp.X86.GetListSites

namespace SectorLisp.X86
set_option autoImplicit false

def getListTokenCallInstruction : RuntimeCore.Instruction := getListSiteInstruction .tokenCall

/-- GetList288's actual E8 33 FF calls86 and saves291. The certificate
consumes only its three pinned bytes, independently of writable lookahead. -/
theorem get_list_token_call_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 3).map (fun i => binaryByte (288+i))++suffix)=
      some (getListTokenCallInstruction,3) :=
  get_list_site_certificate .tokenCall suffix

theorem get_list_token_call_step {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=288) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st=some (RuntimeCore.execute auxiliary getListTokenCallInstruction 3 st) :=
  get_list_site_step code .tokenCall entry auxiliary

theorem get_list_token_call_actual {st out : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=288) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary getListTokenCallInstruction 3 st :=
  get_list_site_actual code .tokenCall entry actual

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_token_call_certificate
#print axioms SectorLisp.X86.get_list_token_call_step
#print axioms SectorLisp.X86.get_list_token_call_actual
