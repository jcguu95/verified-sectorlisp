import SlispCompiler.Correctness.FullImageEvalAtomSourceLiveBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame

/- Preserve the existing return API and add the firmware bytes needed by the
next READ/PRINT call. Producers must establish this at their actual endpoint.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

structure FullImageEvalSourceFirmwareReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (localEnvironment result : Ptr)
    : Prop extends FullImageEvalSourceReturn image output before final limit reserve localEnvironment result where
  firmware : FullImageTeletypeStubLoaded final.bus.machine.arch

structure FullImageEvalSourceLiveFirmwareReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (localEnvironment result : Ptr)
    : Prop extends FullImageEvalSourceLiveReturn image output before final limit reserve localEnvironment result where
  firmware : FullImageTeletypeStubLoaded final.bus.machine.arch

theorem FullImageEvalSourceReturn.with_firmware_frame
    {image : Image} {output : AssemblyConcrete.RuntimeEvalState} {before final : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment result : Ptr}
    (returned : FullImageEvalSourceReturn image output before final limit reserve localEnvironment result)
    (frame : FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch)
    (loaded : FullImageTeletypeStubLoaded before.bus.machine.arch) :
    FullImageEvalSourceFirmwareReturn image output before final limit reserve localEnvironment result :=
  ⟨returned,frame.teletype loaded⟩

theorem FullImageEvalSourceLiveReturn.with_firmware_frame
    {image : Image} {output : AssemblyConcrete.RuntimeEvalState} {before final : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment result : Ptr}
    (returned : FullImageEvalSourceLiveReturn image output before final limit reserve localEnvironment result)
    (frame : FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch)
    (loaded : FullImageTeletypeStubLoaded before.bus.machine.arch) :
    FullImageEvalSourceLiveFirmwareReturn image output before final limit reserve localEnvironment result :=
  ⟨returned,frame.teletype loaded⟩

end SlispCompiler.Correctness
