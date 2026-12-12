module

public import DiskCovering.N27.Lower.Classification.OneDeepFamily
meta import DiskCovering.N27.Lower.Classification.OneDeepFamily

@[expose] public section

namespace DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor
open DiskCovering.N27.Lower.Classification.OneDeepFamily

def families : Fin 2 → Family := ![
  { base := {
    low := (0 / 1)
    high := (15397795 / 23079559)
    linear := (-211 / 100)
    quadratic := (41 / 40)
    outer := (786163 / 1000000)
    star := (0 / 1)
    mixSingle := (0 / 1)
    mixDouble := (0 / 1)
    singleLimit := (0 / 1)
    doubleLimit := (0 / 1)
    outerLimit := (23 / 125)
    singles := 0
    doubles := 0
    radial := [((14 / 5), (2551 / 62500)), ((29 / 10), (21939 / 500000)), ((3 / 1), (46091 / 1000000)), ((31 / 10), (1839 / 125000))] }
    active := ![true, false, false, false]
    mixes := ![(0 / 1), (0 / 1), (0 / 1), (0 / 1)]
    limits := ![(763 / 1250), (0 / 1), (0 / 1), (0 / 1)]
    auxiliaryLimit := (25424709504889 / 500000000000000) },
  { base := {
    low := (0 / 1)
    high := (15397795 / 23079559)
    linear := (-211 / 100)
    quadratic := (41 / 40)
    outer := (258039 / 80000)
    star := (0 / 1)
    mixSingle := (0 / 1)
    mixDouble := (0 / 1)
    singleLimit := (0 / 1)
    doubleLimit := (0 / 1)
    outerLimit := (77913123 / 100000000)
    singles := 0
    doubles := 0
    radial := [((29 / 10), (255443 / 50000000)), ((59 / 20), (507471 / 50000000)), ((31 / 10), (3497903 / 100000000)), ((63 / 20), (3653091 / 100000000)), ((16 / 5), (833979 / 100000000))] }
    active := ![true, false, false, false]
    mixes := ![(0 / 1), (0 / 1), (0 / 1), (0 / 1)]
    limits := ![(279 / 250), (0 / 1), (0 / 1), (0 / 1)]
    auxiliaryLimit := (1562477596327763 / 50000000000000000) } ]

theorem analytic_check : ∀ i : Fin 2, (families i).base.analyticCheck = true := by
  native_decide

end DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor
