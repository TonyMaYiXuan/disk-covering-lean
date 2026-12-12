module

public import DiskCovering.N30.Lower.B17.OneDeep.SourceRows
meta import DiskCovering.N30.Lower.B17.OneDeep.SourceRows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block000
open DiskCovering.N30.Lower.Classification Classification.TenDisk

def table : Fin 7→Rule := ![
  ⟨⟨0,600⟩,7,16,(-41),1,31969⟩,
  ⟨⟨600,1200⟩,7,16,(-123),14,31969⟩,
  ⟨⟨1200,1800⟩,7,16,(-208),39,31969⟩,
  ⟨⟨1800,2400⟩,7,16,(-297),81,31969⟩,
  ⟨⟨2400,3000⟩,7,16,(-394),142,31969⟩,
  ⟨⟨3000,3600⟩,7,16,(-499),227,31969⟩,
  ⟨⟨3600,4200⟩,7,16,(-615),344,31969⟩]

theorem accepted : ∀ i,(table i).passes 4=true := by native_decide
attribute [irreducible] table

theorem prices {u : ℝ} (hu : 0≤u ∧ u≤4200) :
    ∃ F : SourcePrice 4,F.span.Mem u := by
  by_cases b0 : u≤600
  · refine ⟨(table 0).price (accepted 0),?_⟩
    change ((table 0).span.lo:ℝ)≤u ∧ u≤((table 0).span.hi:ℝ)
    rw [show (table 0).span.lo=0 from by native_decide,show (table 0).span.hi=600 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  by_cases b1 : u≤1200
  · refine ⟨(table 1).price (accepted 1),?_⟩
    change ((table 1).span.lo:ℝ)≤u ∧ u≤((table 1).span.hi:ℝ)
    rw [show (table 1).span.lo=600 from by native_decide,show (table 1).span.hi=1200 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  by_cases b2 : u≤1800
  · refine ⟨(table 2).price (accepted 2),?_⟩
    change ((table 2).span.lo:ℝ)≤u ∧ u≤((table 2).span.hi:ℝ)
    rw [show (table 2).span.lo=1200 from by native_decide,show (table 2).span.hi=1800 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  by_cases b3 : u≤2400
  · refine ⟨(table 3).price (accepted 3),?_⟩
    change ((table 3).span.lo:ℝ)≤u ∧ u≤((table 3).span.hi:ℝ)
    rw [show (table 3).span.lo=1800 from by native_decide,show (table 3).span.hi=2400 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  by_cases b4 : u≤3000
  · refine ⟨(table 4).price (accepted 4),?_⟩
    change ((table 4).span.lo:ℝ)≤u ∧ u≤((table 4).span.hi:ℝ)
    rw [show (table 4).span.lo=2400 from by native_decide,show (table 4).span.hi=3000 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  by_cases b5 : u≤3600
  · refine ⟨(table 5).price (accepted 5),?_⟩
    change ((table 5).span.lo:ℝ)≤u ∧ u≤((table 5).span.hi:ℝ)
    rw [show (table 5).span.lo=3000 from by native_decide,show (table 5).span.hi=3600 from by native_decide]
    push_cast
    constructor <;> linarith [hu.1,hu.2]
  refine ⟨(table 6).price (accepted 6),?_⟩
  change ((table 6).span.lo:ℝ)≤u ∧ u≤((table 6).span.hi:ℝ)
  rw [show (table 6).span.lo=3600 from by native_decide,show (table 6).span.hi=4200 from by native_decide]
  push_cast
  constructor <;> linarith [hu.1,hu.2]

end DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block000
