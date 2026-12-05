module

public import DiskCovering.N10.Configuration

@[expose] public section

/-!
Actual 10-disk upper construction, specialized to the same radius defined by
Root/ExactRoot. No radius equation or boundary-covering premise is assumed.
-/

namespace DiskCovering.N10
noncomputable section

theorem centers_cover : covers 10 centers radius := by
  have hr0 : 0 ≤ radius := by linarith [radius_coarse_bounds.1]
  have hr1 : radius < 1 := by linarith [radius_coarse_bounds.2]
  exact RegularWheel.regularWheel_covers (by norm_num : 2 ≤ 9) hr0 hr1 radius_ring_relation

theorem feasible_n : feasible 10 radius := ⟨centers, centers_cover⟩

theorem optimalRadius_le_radius : optimalRadius 10 ≤ radius :=
  csInf_le (feasible_bddBelow 10) feasible_n

end
end DiskCovering.N10
