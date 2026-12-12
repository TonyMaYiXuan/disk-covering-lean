module

public import DiskCovering.N16.Root.Radius
public import DiskCovering.Exact.Interval.Interval

@[expose] public section

namespace DiskCovering.N16.Root.RadiusBox
open Exact.Root (preconditioned)

open Exact.Interval Exact.Root.BoxContraction

-- BEGIN PUBLISHED BOX DATA
def radiusBounds : Exact.Interval.Bounds :=
  ⟨0.3082198018986178488701032692218148320061064207175961711836933, 0.3082198018986178488701032692218148320061064207175961711836934⟩
-- END PUBLISHED BOX DATA

theorem root_distance_le :
    ‖(exactRoot.t, exactRoot.R) - rootCenter‖ ≤ (boxRadius : ℝ) / 98 := by
  let p : Point := (exactRoot.t, exactRoot.R)
  have hp : InRootBox p.1 p.2 := exactRoot.inBox
  have hz : rootSystem p = 0 := (rootSystem_zero_iff hp).mpr exactRoot.stationary
  have hfix : rootMap p = p := by
    simp only [rootMap, preconditioned, hz, map_zero, sub_zero]
  have hl := rootMap_lipschitz hp rootCenter_mem
  have ht := norm_sub_le_norm_sub_add_norm_sub (rootMap p) (rootMap rootCenter) rootCenter
  rw [hfix] at hl ht
  have hc := rootMap_center
  change ‖p - rootCenter‖ ≤ (boxRadius : ℝ) / 98
  linarith

theorem radius_mem : Contains radiusBounds radius := by
  have hs := (norm_prod_le_iff.mp root_distance_le).2
  have hR : Contains
      ⟨RCenter - boxRadius/98, RCenter + boxRadius/98⟩ exactRoot.R := by
    change |exactRoot.R - (RCenter : ℝ)| ≤ (boxRadius : ℝ)/98 at hs
    rcases abs_le.mp hs with ⟨hl, hu⟩
    constructor <;> push_cast <;> linarith
  have hr := Exact.Interval.inv
    (by decide +kernel : CheckInv
      ⟨RCenter - boxRadius/98, RCenter + boxRadius/98⟩ radiusBounds) hR
  simpa only [radius, ExactRoot.radius, one_div] using hr

end DiskCovering.N16.Root.RadiusBox
