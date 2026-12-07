import SectorLisp.AssemblyReadResources
import SectorLisp.X86.GetObjectPreparedAtomReader

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Initial RAM facts for a missing name. Arithmetic space/separation follows
from the computed semantic frontier and whole resource budget below. This
predicate supplies neither an execution nor a successful machine output. -/
structure ReaderAppendMemory (reader : AssemblyReader.ReaderState) (before : State)
    (token : List Byte) : Prop where
  codeSeparate : 471≤reader.finish
  fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish
  empty : before.memory (physical (before.segments .ds)
    (BitVec.ofNat 16 (reader.finish+token.length+1)))=0

/-- In the missing-name branch, the computed final frontier is exactly the
append end. Its whole stack budget derives all destination separation, while
sourceRoom and the actual initial RAM facts remain explicit. -/
theorem reader_append_resources_of_budget {reader : AssemblyReader.ReaderState}
    {before : State} {token : List Byte} {budget : Nat}
    (missing : firstInitialName token reader.records=none)
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      (before.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (memory : ReaderAppendMemory reader before token) :
    InternAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish token := by
  change 16≤budget at allowance
  have table := resources.table
  change (internName token reader.records reader.finish).finish<(before.regs .sp).toNat-budget at table
  rw [intern_name_new missing] at table
  change reader.finish+token.length+1<(before.regs .sp).toNat-budget at table
  have upper := resources.stackUpper
  exact ⟨sourceRoom,by omega,memory.codeSeparate,by omega,by omega,memory.fields,memory.empty⟩

/-- Atomic prepared GetObject185 constructs its actual return from the
computed atom and unified resources. The genuine caller token/AL/DI relations,
scratch tail room and conditional initial append RAM are still explicit;
there is no recursive reader execution/post premise. -/
theorem get_object_atom_resource_base {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    {token : List Byte} {budget : Nat}
    (notOpening : token≠[40]) (nonempty : token≠[])
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      (before.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (rep : AssemblyReaderRep reader before world)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (memory : firstInitialName token reader.records=none → ReaderAppendMemory reader before token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (es : before.segments .es=0x7c0) (forward : before.flags.direction=false)
    (zero : readByteReg before .bh=0) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world world [] ∧
      AssemblyReader.ReadObject context token reader (AssemblyReader.internState reader token)
        (.atom (internName token reader.records reader.finish).symbol) [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) before out world
        (.atom (internName token reader.records reader.finish).symbol) := by
  have localRoom : 16≤budget := allowance
  have stack := resources.stackRoom
  have names := AssemblyReader.reader_name_frame_intern reader token
  have table := resources.table
  have initialTable : reader.finish<(before.regs .sp).toNat-2 := by
    have monotone := names.1
    omega
  have fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  exact get_object_prepared_atom_reader rep tokenRep destination classification notOpening nonempty code entry
    es forward zero cs ss (by omega) resources.stackUpper fields initialTable
    (fun missing => reader_append_resources_of_budget missing resources allowance sourceRoom (memory missing))

/-- A non-opening ObjectStack derivation has the exact computed atom, output
state and empty event list. Its local budget and the previous constructor
therefore give the common machine return for that original semantic result. -/
theorem get_object_atom_resource_derivation {context : AssemblyReader.ReaderContext}
    {reader output : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    {token : List Byte} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ObjectStack context token reader output value events budget)
    (notOpening : token≠[40])
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (rep : AssemblyReaderRep reader before world)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (memory : firstInitialName token reader.records=none → ReaderAppendMemory reader before token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (es : before.segments .es=0x7c0) (forward : before.flags.direction=false)
    (zero : readByteReg before .bh=0) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world world events ∧ ReaderProcedurePost reader output before out world value := by
  have nonempty : token≠[] := by
    cases certificate with
    | atom different nonempty => exact nonempty
    | list child => exact False.elim (notOpening rfl)
  obtain ⟨outputSame,valueSame,eventSame⟩ := AssemblyReader.read_object_atom_exact notOpening
    (AssemblyReader.object_stack_semantics certificate)
  have allowance := AssemblyReader.object_stack_local certificate
  have exactResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      (before.regs .sp).toNat budget := by
    rw [←outputSame]
    exact resources
  obtain ⟨count,out,steps,bios,semantic,post⟩ := get_object_atom_resource_base (context := context)
    notOpening nonempty exactResources allowance rep tokenRep destination classification sourceRoom memory
    code entry es forward zero cs ss
  rw [←eventSame] at bios
  rw [←outputSame,←valueSame] at post
  exact ⟨count,out,steps,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_append_resources_of_budget
#print axioms SectorLisp.X86.get_object_atom_resource_base
#print axioms SectorLisp.X86.get_object_atom_resource_derivation
