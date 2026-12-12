module

public import DiskCovering.N29.Lower.B17.K11.JumpCoverData
meta import DiskCovering.N29.Lower.B17.K11.JumpCoverData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover
open Exact.Interval DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.DualCover

def original := integerBox (root .jump false false)
def result := verify bank .jump false false original tree

theorem covers_root : insideBox (root .jump false false) (physicalBox original)=true := by native_decide
theorem root_sound (checked : result=true) {t : Vars} {l y : ℝ} (inside : Inside (root .jump false false) t)
    (geom : Edges t) (ext : Extra .jump false false t) :
    -(tol (tag .jump):ℝ)≤fee .jump false false t l y :=
  verify_sound tree (subset_sound inside covers_root) geom ext checked

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover

set_option maxRecDepth 100000 in
theorem checked : result=true := by native_decide

theorem all_unmarked_jumps {t : Vars} {l y : ℝ} (inside : Inside (root .jump false false) t)
    (geom : Edges t) (ext : Extra .jump false false t) :
    -(tol (tag .jump):ℝ)≤fee .jump false false t l y := root_sound checked inside geom ext

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover
