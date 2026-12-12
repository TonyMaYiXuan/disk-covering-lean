module

public import DiskCovering.N30.Lower.B17.OneDeep.SourceRows
meta import DiskCovering.N30.Lower.B17.OneDeep.SourceRows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block001
open DiskCovering.N30.Lower.Classification Classification.TenDisk

def table : Fin 12→Rule := ![
  ⟨⟨3050,3150⟩,9,4,(-463),196,102298⟩,
  ⟨⟨3150,3250⟩,9,4,(-481),211,102298⟩,
  ⟨⟨3250,3350⟩,9,4,(-499),227,102298⟩,
  ⟨⟨3350,3450⟩,9,4,(-518),244,102298⟩,
  ⟨⟨3450,3550⟩,9,4,(-537),262,102298⟩,
  ⟨⟨3550,3650⟩,9,4,(-556),281,102298⟩,
  ⟨⟨3650,3750⟩,9,4,(-575),301,102298⟩,
  ⟨⟨3750,3850⟩,9,4,(-595),322,102298⟩,
  ⟨⟨3850,3950⟩,9,4,(-615),344,102298⟩,
  ⟨⟨3950,4050⟩,9,4,(-636),366,102298⟩,
  ⟨⟨4050,4150⟩,9,4,(-657),390,102298⟩,
  ⟨⟨4150,4200⟩,9,4,(-673),409,102298⟩]

theorem accepted : ∀ i,(table i).passes 5=true := by native_decide
attribute [irreducible] table

theorem prices {u : ℝ} (hu : 3050≤u ∧ u≤4200) :
    ∃ F : SourcePrice 5,F.span.Mem u := by
  by_cases b0 : u≤3150
  · refine ⟨(table 0).price (accepted 0),?_⟩
    change ((table 0).span.lo:ℝ)≤u ∧ u≤((table 0).span.hi:ℝ)
    rw [show (table 0).span.lo=3050 from by native_decide,show (table 0).span.hi=3150 from by native_decide]
    change (3050:ℝ)≤u ∧ u≤3150
    constructor <;> linarith [hu.1,hu.2]
  by_cases b1 : u≤3250
  · refine ⟨(table 1).price (accepted 1),?_⟩
    change ((table 1).span.lo:ℝ)≤u ∧ u≤((table 1).span.hi:ℝ)
    rw [show (table 1).span.lo=3150 from by native_decide,show (table 1).span.hi=3250 from by native_decide]
    change (3150:ℝ)≤u ∧ u≤3250
    constructor <;> linarith [hu.1,hu.2]
  by_cases b2 : u≤3350
  · refine ⟨(table 2).price (accepted 2),?_⟩
    change ((table 2).span.lo:ℝ)≤u ∧ u≤((table 2).span.hi:ℝ)
    rw [show (table 2).span.lo=3250 from by native_decide,show (table 2).span.hi=3350 from by native_decide]
    change (3250:ℝ)≤u ∧ u≤3350
    constructor <;> linarith [hu.1,hu.2]
  by_cases b3 : u≤3450
  · refine ⟨(table 3).price (accepted 3),?_⟩
    change ((table 3).span.lo:ℝ)≤u ∧ u≤((table 3).span.hi:ℝ)
    rw [show (table 3).span.lo=3350 from by native_decide,show (table 3).span.hi=3450 from by native_decide]
    change (3350:ℝ)≤u ∧ u≤3450
    constructor <;> linarith [hu.1,hu.2]
  by_cases b4 : u≤3550
  · refine ⟨(table 4).price (accepted 4),?_⟩
    change ((table 4).span.lo:ℝ)≤u ∧ u≤((table 4).span.hi:ℝ)
    rw [show (table 4).span.lo=3450 from by native_decide,show (table 4).span.hi=3550 from by native_decide]
    change (3450:ℝ)≤u ∧ u≤3550
    constructor <;> linarith [hu.1,hu.2]
  by_cases b5 : u≤3650
  · refine ⟨(table 5).price (accepted 5),?_⟩
    change ((table 5).span.lo:ℝ)≤u ∧ u≤((table 5).span.hi:ℝ)
    rw [show (table 5).span.lo=3550 from by native_decide,show (table 5).span.hi=3650 from by native_decide]
    change (3550:ℝ)≤u ∧ u≤3650
    constructor <;> linarith [hu.1,hu.2]
  by_cases b6 : u≤3750
  · refine ⟨(table 6).price (accepted 6),?_⟩
    change ((table 6).span.lo:ℝ)≤u ∧ u≤((table 6).span.hi:ℝ)
    rw [show (table 6).span.lo=3650 from by native_decide,show (table 6).span.hi=3750 from by native_decide]
    change (3650:ℝ)≤u ∧ u≤3750
    constructor <;> linarith [hu.1,hu.2]
  by_cases b7 : u≤3850
  · refine ⟨(table 7).price (accepted 7),?_⟩
    change ((table 7).span.lo:ℝ)≤u ∧ u≤((table 7).span.hi:ℝ)
    rw [show (table 7).span.lo=3750 from by native_decide,show (table 7).span.hi=3850 from by native_decide]
    change (3750:ℝ)≤u ∧ u≤3850
    constructor <;> linarith [hu.1,hu.2]
  by_cases b8 : u≤3950
  · refine ⟨(table 8).price (accepted 8),?_⟩
    change ((table 8).span.lo:ℝ)≤u ∧ u≤((table 8).span.hi:ℝ)
    rw [show (table 8).span.lo=3850 from by native_decide,show (table 8).span.hi=3950 from by native_decide]
    change (3850:ℝ)≤u ∧ u≤3950
    constructor <;> linarith [hu.1,hu.2]
  by_cases b9 : u≤4050
  · refine ⟨(table 9).price (accepted 9),?_⟩
    change ((table 9).span.lo:ℝ)≤u ∧ u≤((table 9).span.hi:ℝ)
    rw [show (table 9).span.lo=3950 from by native_decide,show (table 9).span.hi=4050 from by native_decide]
    change (3950:ℝ)≤u ∧ u≤4050
    constructor <;> linarith [hu.1,hu.2]
  by_cases b10 : u≤4150
  · refine ⟨(table 10).price (accepted 10),?_⟩
    change ((table 10).span.lo:ℝ)≤u ∧ u≤((table 10).span.hi:ℝ)
    rw [show (table 10).span.lo=4050 from by native_decide,show (table 10).span.hi=4150 from by native_decide]
    change (4050:ℝ)≤u ∧ u≤4150
    constructor <;> linarith [hu.1,hu.2]
  refine ⟨(table 11).price (accepted 11),?_⟩
  change ((table 11).span.lo:ℝ)≤u ∧ u≤((table 11).span.hi:ℝ)
  rw [show (table 11).span.lo=4150 from by native_decide,show (table 11).span.hi=4200 from by native_decide]
  change (4150:ℝ)≤u ∧ u≤4200
  constructor <;> linarith [hu.1,hu.2]

end DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block001
