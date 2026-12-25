import SlispCompiler.Correctness.FullImageBuiltinSelectionTrace

/- All four actual comparison pairs for every bounded source symbol.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageBuiltinSelectionCount (symbol : Nat) : Nat :=
  if symbol=28 then 2 else if symbol=23 then 4 else if symbol=34 then 6 else 8

def fullImageBuiltinSelectionTarget (symbol : Nat) : Word :=
  if symbol=28 then 159 else if symbol=23 then 180 else if symbol=34 then 385 else if symbol<42 then 384 else 276

variable {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
  {localEnvironment : Ptr} {world : SectorLisp.X86.BiosWorld} {environment : InterruptLifecycle.Environment Memory}
  {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}

/-- Source symbol cases determine the exact number of actual CMP/branch pairs.
The complete trace is constructed, including all preceding false branches. -/
theorem fullCompile_builtin_symbol_selection_trace {text : String} {symbol : Nat} {before : InputControl.State Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol)) (bound : symbol≤50)
    (entry : before.bus.machine.arch.ip=260)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events, FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile before final (fullImageBuiltinSelectionCount symbol) events ∧
      final.bus.machine.arch.ip=fullImageBuiltinSelectionTarget symbol := by
  obtain ⟨first,events1,trace1,ip1⟩ := fullCompile_builtin_symbol_pair_trace .print compiled pre data word bound entry platform quiet
  by_cases print : symbol=28
  · refine ⟨first,events1,?_,?_⟩
    · simpa [fullImageBuiltinSelectionCount,print] using trace1
    · simpa [fullImageBuiltinSelectionTarget,FullImageBuiltinCompareSite.symbolTest,
        FullImageBuiltinCompareSite.immediate,FullImageBuiltinCompareSite.target,print] using ip1
  · have entry1 : first.bus.machine.arch.ip=264 := by
      simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
        FullImageBuiltinCompareSite.site,print] using ip1
    have word1 := (congrFun trace1.frame.registers .ax).trans word
    obtain ⟨second,events2,trace2,ip2⟩ := fullCompile_builtin_symbol_pair_trace .read compiled trace1.common trace1.data word1 bound entry1
      platform {trace1.quiet with inputs:=rfl}
    have trace12 := trace1.trans trace2
    by_cases read : symbol=23
    · refine ⟨second,events1++events2,?_,?_⟩
      · simpa [fullImageBuiltinSelectionCount,print,read] using trace12
      · simpa [fullImageBuiltinSelectionTarget,FullImageBuiltinCompareSite.symbolTest,
          FullImageBuiltinCompareSite.immediate,FullImageBuiltinCompareSite.target,print,read] using ip2
    · have entry2 : second.bus.machine.arch.ip=268 := by
        simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
          FullImageBuiltinCompareSite.site,read] using ip2
      have word2 := (congrFun trace12.frame.registers .ax).trans word
      obtain ⟨third,events3,trace3,ip3⟩ := fullCompile_builtin_symbol_pair_trace .car compiled trace12.common trace12.data word2 bound entry2
        platform {trace12.quiet with inputs:=rfl}
      have trace123 := trace12.trans trace3
      by_cases car : symbol=34
      · refine ⟨third,(events1++events2)++events3,?_,?_⟩
        · simpa [fullImageBuiltinSelectionCount,print,read,car] using trace123
        · simpa [fullImageBuiltinSelectionTarget,FullImageBuiltinCompareSite.symbolTest,
            FullImageBuiltinCompareSite.immediate,FullImageBuiltinCompareSite.target,print,read,car] using ip3
      · have entry3 : third.bus.machine.arch.ip=272 := by
          simpa [FullImageBuiltinCompareSite.symbolTest,FullImageBuiltinCompareSite.immediate,
            FullImageBuiltinCompareSite.site,car] using ip3
        have word3 := (congrFun trace123.frame.registers .ax).trans word
        obtain ⟨final,events4,trace4,ip4⟩ := fullCompile_builtin_symbol_pair_trace .cdr compiled trace123.common trace123.data word3 bound entry3
          platform {trace123.quiet with inputs:=rfl}
        have trace1234 := trace123.trans trace4
        refine ⟨final,((events1++events2)++events3)++events4,?_,?_⟩
        · simpa [fullImageBuiltinSelectionCount,print,read,car] using trace1234
        · simpa [fullImageBuiltinSelectionTarget,FullImageBuiltinCompareSite.symbolTest,
            FullImageBuiltinCompareSite.immediate,FullImageBuiltinCompareSite.target,
            FullImageBuiltinCompareSite.site,print,read,car] using ip4
end SlispCompiler.Correctness
