import SlispCompiler.Machine
import SlispCompiler.X86Memory

namespace SlispCompiler
open SectorLisp.X86

def initialMemoryCache (image : Image) (st : State) : MemoryCache := Id.run do
  let ds := BitVec.ofNat 16 image.layout.segment
  let cs := BitVec.ofNat 16 image.executionSegment
  let addresses := image.dataBytes.map (fun (i,_) => physical ds (BitVec.ofNat 16 i)) ++
    (List.range 471).map (fun i => physical ds (BitVec.ofNat 16 i)) ++
    image.runtimeCode.map (fun (i,_) => physical cs (BitVec.ofNat 16 i)) ++
    (List.range image.code.length).map (fun i => physical cs (BitVec.ofNat 16 (image.layout.codeStart+i))) ++
    wordAddresses (physical (st.segments .ss) (st.regs .sp)) ++
    [64,65,66,67,88,89,90,91,0xf0100,0xf0200].map (BitVec.ofNat 20)
  let mut bytes : Std.HashMap Nat Byte := {}
  for address in addresses do bytes := bytes.insert address.toNat (st.memory address)
  return ⟨st.memory,bytes⟩

end SlispCompiler
