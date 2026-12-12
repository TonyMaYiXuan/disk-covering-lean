module

public import DiskCovering.N27.Lower.Classification.OneDeepFamily
meta import DiskCovering.N27.Lower.Classification.OneDeepFamily

@[expose] public section

namespace DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve
open DiskCovering.N27.Lower.Classification.OneDeepFamily

def families : Fin 2 → Family := ![
  { base := {
    low := (0 / 1)
    high := (15397795 / 23079559)
    linear := (-211 / 100)
    quadratic := (41 / 40)
    outer := (30 / 1)
    star := (48938253 / 20000000)
    mixSingle := (0 / 1)
    mixDouble := (0 / 1)
    singleLimit := (0 / 1)
    doubleLimit := (0 / 1)
    outerLimit := (7 / 1)
    singles := 0
    doubles := 0
    radial := [((29 / 10), (100425243 / 100000000)), ((3 / 1), (21741349 / 20000000)), ((31 / 10), (2080237 / 2500000)), ((16 / 5), (1824343 / 100000000))] }
    active := ![true, true, true, false]
    mixes := ![(0 / 1), (78170989 / 100000000), (0 / 1), (0 / 1)]
    limits := ![(831 / 100), (967 / 200), (369 / 100), (0 / 1)]
    auxiliaryLimit := (50104070350426181 / 50000000000000000) },
  { base := {
    low := (0 / 1)
    high := (15397795 / 23079559)
    linear := (-211 / 100)
    quadratic := (41 / 40)
    outer := (1850707993 / 100000000)
    star := (6851781 / 5000000)
    mixSingle := (0 / 1)
    mixDouble := (0 / 1)
    singleLimit := (0 / 1)
    doubleLimit := (0 / 1)
    outerLimit := (8621 / 2000)
    singles := 0
    doubles := 0
    radial := [((17 / 10), (46547 / 3125000)), ((9 / 5), (814753 / 20000000)), ((19 / 10), (127749 / 100000000)), ((29 / 10), (3651491 / 6250000)), ((3 / 1), (1678463 / 3125000)), ((31 / 10), (42320699 / 100000000))] }
    active := ![true, true, false, true]
    mixes := ![(0 / 1), (18749717 / 25000000), (0 / 1), (99161 / 12500000)]
    limits := ![(5149 / 1000), (1497 / 500), (0 / 1), (787 / 400)]
    auxiliaryLimit := (14032213774883519 / 25000000000000000) }]

theorem analytic_check : ∀ i : Fin 2, (families i).base.analyticCheck = true := by
  native_decide

end DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve
