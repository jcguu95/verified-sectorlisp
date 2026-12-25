import SlispCompiler.Correctness.FullImageCompilerPreparedNamespaceChain
import SlispCompiler.Correctness.FullImageSymbolScanUniqueness
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- The complete initial RAM namespace includes all31 fixed NUL records, not
   merely the eleven source builtin names. Source preparation appends LAMBDA
   and exactly its contiguous dynamic records. This is the structural chain;
   actual loader bytes and the terminal zero are separate proof obligations.
   Aided by Muse Spark and Codex. -/
def compilerNameBytes (record : Nat × String) : Nat × List Byte :=
  (record.1,record.2.toUTF8.toList.map UInt8.toBitVec)

theorem compiler_byte_list_loop_length (bytes : ByteArray) (index : Nat) (acc : List UInt8) :
    (ByteArray.toList.loop bytes index acc).length=bytes.size-index+acc.length := by
  rw [ByteArray.toList.loop.eq_1]
  split
  · rw [compiler_byte_list_loop_length bytes (index+1) (bytes.get! index::acc),List.length_cons]
    omega
  · simp only [List.length_reverse]
    omega
termination_by bytes.size-index

theorem compiler_name_byte_length (name : String) :
    (name.toUTF8.toList.map UInt8.toBitVec).length=name.toUTF8.size := by
  simp only [List.length_map,ByteArray.toList,compiler_byte_list_loop_length,
    Nat.sub_zero,List.length_nil,Nat.add_zero]

theorem compiler_source_name_scan_chain {start finish : Nat} {records : List (Nat × String)}
    (chain : CompilerSourceNameChain start records finish) :
    initialSymbolChain start (records.map compilerNameBytes) finish=true := by
  induction records generalizing start with
  | nil =>
    change finish=start at chain
    simp [initialSymbolChain,chain]
  | cons record rest ih =>
    rcases record with ⟨offset,name⟩
    rcases chain with ⟨same,tail⟩
    simpa only [List.map_cons,compilerNameBytes,initialSymbolChain,
      Bool.and_eq_true,beq_iff_eq,compiler_name_byte_length] using And.intro same (ih tail)

theorem compiler_symbol_scan_chain_append {start middle finish : Nat}
    {first second : List (Nat × List Byte)}
    (left : initialSymbolChain start first middle=true)
    (right : initialSymbolChain middle second finish=true) :
    initialSymbolChain start (first++second) finish=true := by
  induction first generalizing start with
  | nil =>
    have same : start=middle := by simpa only [initialSymbolChain,beq_iff_eq] using left
    simpa only [List.nil_append,same] using right
  | cons record rest ih =>
    rcases record with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest middle=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using left
    simpa only [List.cons_append,initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using
      And.intro parsed.1 (ih parsed.2)

/-- Original table chain determines the full structural RAM scan. Source
builtins are replaced by all31 original binary records, preserving offsets. -/
theorem compiler_initial_namespace_scan_chain {table : SymbolTable}
    (source : CompilerSourceSymbolChain table) :
    ∃ records : List (Nat × String),
      table.records=(builtinSymbols.filter (fun p => p.1<471))++((471,"LAMBDA")::records) ∧
      initialSymbolChain 0
        (initialSymbolRecords++((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes)) table.next=true := by
  obtain ⟨records,same,tail⟩ := source
  have names := compiler_source_name_scan_chain tail
  have lambda : initialSymbolChain 471
      ((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes) table.next=true := by
    simpa only [initialSymbolChain,Bool.and_eq_true,beq_self_eq_true,true_and,List.length_cons,List.length_nil] using names
  exact ⟨records,same,compiler_symbol_scan_chain_append initial_symbol_chain_exact lambda⟩

theorem fullCompile_initial_namespace_scan_chain {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ table : SymbolTable,∃ records : List (Nat × String),
      image.symbols=table.records ∧
      table.records=(builtinSymbols.filter (fun p => p.1<471))++((471,"LAMBDA")::records) ∧
      initialSymbolChain 0
        (initialSymbolRecords++((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes)) table.next=true := by
  obtain ⟨table,source,same⟩ := fullCompile_original_namespace_chain compiled
  obtain ⟨records,tableSame,scan⟩ := compiler_initial_namespace_scan_chain source
  exact ⟨table,records,same,tableSame,scan⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_name_byte_length
#print axioms SlispCompiler.Correctness.compiler_source_name_scan_chain
#print axioms SlispCompiler.Correctness.compiler_symbol_scan_chain_append
#print axioms SlispCompiler.Correctness.compiler_initial_namespace_scan_chain
#print axioms SlispCompiler.Correctness.fullCompile_initial_namespace_scan_chain

#print axioms SlispCompiler.Correctness.compiler_byte_list_loop_length
