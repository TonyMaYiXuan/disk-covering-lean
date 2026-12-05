module

public import DiskCovering.N9.Configuration

@[expose] public section

/-!
Actual 9-disk upper construction, specialized to the same radius defined by
Root/ExactRoot. No radius equation or boundary-covering premise is assumed.
-/

namespace DiskCovering.N9
noncomputable section

theorem centers_cover : covers 9 centers radius := by
  have hr0 : 0 ≤ radius := by linarith [radius_coarse_bounds.1]
  have hr1 : radius < 1 := by linarith [radius_coarse_bounds.2]
  exact RegularWheel.regularWheel_covers (by norm_num : 2 ≤ 8) hr0 hr1 radius_ring_relation

theorem feasible_n : feasible 9 radius := ⟨centers, centers_cover⟩

theorem optimalRadius_le_radius : optimalRadius 9 ≤ radius :=
  csInf_le (feasible_bddBelow 9) feasible_n

end
end DiskCovering.N9
