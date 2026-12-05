import SectorLisp.GC

namespace SectorLisp

theorem lsp_representation_demo {h k : Heap} (hk : Extends h k)
    {p v} (hv : Represents h p v) : Represents k p v := by
  exact represents_mono hk hv

end SectorLisp
