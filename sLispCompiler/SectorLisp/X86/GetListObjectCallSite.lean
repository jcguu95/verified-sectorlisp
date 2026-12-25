import SectorLisp.X86.GetListSites

namespace SectorLisp.X86
set_option autoImplicit false

def getListObjectCallInstruction : RuntimeCore.Instruction := getListSiteInstruction .objectCall

/-- GetList295's actual E8 8F FF calls185 and saves298. The certificate
consumes only its three pinned bytes, independently of writable lookahead. -/
theorem get_list_object_call_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 3).map (fun i => binaryByte (295+i))++suffix)=
      some (getListObjectCallInstruction,3) :=
  get_list_site_certificate .objectCall suffix

theorem get_list_object_call_step {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=295) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st=some (RuntimeCore.execute auxiliary getListObjectCallInstruction 3 st) :=
  get_list_site_step code .objectCall entry auxiliary

theorem get_list_object_call_actual {st out : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=295) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary getListObjectCallInstruction 3 st :=
  get_list_site_actual code .objectCall entry actual

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_object_call_certificate
#print axioms SectorLisp.X86.get_list_object_call_step
#print axioms SectorLisp.X86.get_list_object_call_actual
