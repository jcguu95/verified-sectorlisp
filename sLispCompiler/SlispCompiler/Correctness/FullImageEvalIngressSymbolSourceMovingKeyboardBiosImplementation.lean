import SlispCompiler.Correctness.FullImageEvalIngressSymbolSourceKeyboardBiosImplementation
import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/- Both real Eval ingresses retain arbitrary source Assoc and the complete
   keyboard environment. Reuse the accepted fixed-cursor machine proof and
   record its actual cursor in the common mutual-source interface.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_symbol_source_moving_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {symbol limit reserve : Nat} {localEnvironment result : Ptr}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nonzero : symbol≠0)
    (association : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image semantic semantic
      (.atom symbol) localEnvironment result [] worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  exact (fullCompile_eval_ingress_symbol_source_keyboard_bios_implementation ingress auxiliary
    profiles haltProfile waitProfile compiled nonzero association observed).to_moving
    (AssemblyConcrete.Eval.symbol nonzero association)

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_symbol_source_moving_keyboard_bios_implementation
