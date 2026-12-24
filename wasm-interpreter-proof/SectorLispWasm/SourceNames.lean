import SectorLispWasm.EvaluationApplyPrint

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- SOURCE name boundary retained alongside the existing EvalState. It contains
no machine state/run and no correctness field. EvalState itself has no records. -/
structure SourceNames where
  records : List (Nat × List X86.Byte)
  finish : Nat

def SourceNames.ofReader (st : AssemblyReader.ReaderState) : SourceNames := ⟨st.records,st.finish⟩
def SourceNames.reader (names : SourceNames) (st : AssemblyLisp.EvalState) : AssemblyReader.ReaderState :=
  ⟨st,names.records,names.finish,0⟩

/-- Actual READ resets pending from cache, independently of old SOURCE pending. -/
theorem source_names_raw_reader (st : AssemblyReader.ReaderState) :
    readRawState ((SourceNames.ofReader st).reader st.eval)=readRawState st := by
  cases st
  rfl

/-- First offset occurrence supplies SOURCE PRINT spelling; initialization must
still establish the correct record list, including original builtin conventions. -/
def recordSpelling : List (Nat × List X86.Byte) → X86.SymbolNames
  | [] => fun _ => none
  | (offset,name)::records => fun symbol => if symbol=offset then some name else recordSpelling records symbol

def SourceNames.spelling (names : SourceNames) : X86.SymbolNames := recordSpelling names.records

theorem record_spelling_member {records : List (Nat × List X86.Byte)} {offset : Nat} {name : List X86.Byte}
    (found : recordSpelling records offset=some name) : (offset,name)∈records := by
  induction records with
  | nil => simp [recordSpelling] at found
  | cons entry rest ih =>
    rcases entry with ⟨symbol,candidate⟩
    by_cases same : offset=symbol
    · subst symbol
      simp [recordSpelling] at found
      subst candidate
      exact List.mem_cons_self
    · simp only [recordSpelling,if_neg same] at found
      exact List.mem_cons_of_mem _ (ih found)

/-- Appending records preserves EVERY existing first-offset spelling, even when
new records contain the same offset. No uniqueness premise is added. -/
theorem record_spelling_append {records added : List (Nat × List X86.Byte)} {offset : Nat} {name : List X86.Byte}
    (found : recordSpelling records offset=some name) : recordSpelling (records++added) offset=some name := by
  induction records with
  | nil => simp [recordSpelling] at found
  | cons entry rest ih =>
    rcases entry with ⟨symbol,candidate⟩
    by_cases same : offset=symbol
    · simp only [recordSpelling,if_pos same] at found
      simpa only [List.cons_append,recordSpelling,if_pos same] using found
    · simp only [recordSpelling,if_neg same] at found
      simpa only [List.cons_append,recordSpelling,if_neg same] using ih found

/-- Pure SOURCE records append and frontier monotonicity, with explicit witnesses. -/
def SourceNamesExtension (before after : SourceNames) : Prop :=
  ∃ added, after.records=before.records++added ∧ before.finish≤after.finish

theorem SourceNamesExtension.refl (names : SourceNames) : SourceNamesExtension names names :=
  ⟨[],by simp,Nat.le_refl _⟩

theorem SourceNamesExtension.trans {before middle after : SourceNames}
    (first : SourceNamesExtension before middle) (second : SourceNamesExtension middle after) :
    SourceNamesExtension before after := by
  obtain ⟨a,recordsA,frontierA⟩:=first
  obtain ⟨c,recordsC,frontierC⟩:=second
  exact ⟨a++c,by rw [recordsC,recordsA,List.append_assoc],Nat.le_trans frontierA frontierC⟩

theorem SourceNamesExtension.spelling {before after : SourceNames} (extension : SourceNamesExtension before after)
    {offset : Nat} {name : List X86.Byte} (found : before.spelling offset=some name) : after.spelling offset=some name := by
  obtain ⟨added,records,_⟩:=extension
  unfold SourceNames.spelling at *
  rw [records]
  exact record_spelling_append found

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.source_names_raw_reader
#print axioms SectorLisp.WasmBridge.record_spelling_member
#print axioms SectorLisp.WasmBridge.record_spelling_append
#print axioms SectorLisp.WasmBridge.SourceNamesExtension.refl
#print axioms SectorLisp.WasmBridge.SourceNamesExtension.trans
#print axioms SectorLisp.WasmBridge.SourceNamesExtension.spelling
