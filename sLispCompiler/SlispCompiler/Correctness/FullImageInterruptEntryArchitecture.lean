import SlispCompiler.Correctness.FullImageInterruptEntryRam

/- Ordered RAM entry agrees with the actual architectural INT data action.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageInterruptEntry

theorem completed_arch (st : ArchitecturalState) (vector : Byte) (image : Word) :
    (completed st vector image).arch=SectorLisp.X86.interruptData st vector 0 image := by
  simp [completed,targetIP,savedIP,ipWorld,loadedCS,targetCS,savedCS,csWorld,disabled,savedFlags,flagsWorld,initial,
    InterruptBus.start,InterruptBus.afterPush,InterruptBus.disableControl,InterruptBus.afterReadCS,InterruptBus.afterReadIP,
    InterruptBus.stackAddress,InterruptBus.vectorAddress,InterruptControl.Cause.vector,
    OperandBus.refresh,OperandBus.ramPlatform,SectorLisp.X86.interruptData,SectorLisp.X86.interruptVectorAddress,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setMemory,BitVec.sub_sub,
    show (2 : Word)+2=4 by decide,show (4 : Word)+2=6 by decide]
  funext reg;by_cases stack : reg=.sp <;> simp [stack]

theorem advanced_arch (st : ArchitecturalState) (vector : Byte) (image : Word) (length : Nat) :
    (completed (SectorLisp.X86.setIp st (st.ip+BitVec.ofNat 16 length)) vector image).arch=
      SectorLisp.X86.interruptData st vector length image := by
  rw [completed_arch]
  simp [SectorLisp.X86.interruptData,SectorLisp.X86.setIp]

end FullImageInterruptEntry
end SlispCompiler.Correctness
