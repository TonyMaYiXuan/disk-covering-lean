module

public import DiskCovering.N8.Configuration

@[expose] public section

/-!
Actual 8-disk upper construction, specialized to the same radius defined by
Root/ExactRoot. No radius equation or boundary-covering premise is assumed.
-/

namespace DiskCovering.N8
noncomputable section

theorem centers_cover : covers 8 centers radius := by
  have hr0 : 0 ≤ radius := by linarith [radius_coarse_bounds.1]
  have hr1 : radius < 1 := by linarith [radius_coarse_bounds.2]
  exact RegularWheel.regularWheel_covers (by norm_num : 2 ≤ 7) hr0 hr1 radius_ring_relation

theorem feasible_n : feasible 8 radius := ⟨centers, centers_cover⟩

theorem optimalRadius_le_radius : optimalRadius 8 ≤ radius :=
  csInf_le (feasible_bddBelow 8) feasible_n

end
end DiskCovering.N8
