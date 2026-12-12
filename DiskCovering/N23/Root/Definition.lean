module

public import DiskCovering.N23.Root.Isolation

@[expose] public section

namespace DiskCovering.N23.Root

noncomputable def exactRoot : Vector := Classical.choose exists_unique_root.exists

theorem exactRoot_isRoot : IsRoot exactRoot :=
  Classical.choose_spec exists_unique_root.exists

theorem eq_exactRoot (z : Vector) (hz : IsRoot z) : z = exactRoot :=
  exists_unique_root.unique hz exactRoot_isRoot

theorem seam_zero : Program.seam exactRoot = 0 := by
  have h := congrFun exactRoot_isRoot.2 0
  simpa only [equation, Program.equation, Program.seam,
    Matrix.cons_val_zero, Pi.zero_apply] using h

theorem stationary_seam (j : Fin 3) :
    HasDerivAt (fun t => Program.seam (Function.update exactRoot j.succ t))
      0 (exactRoot j.succ) := by
  have h := Program.seam_derivative exactRoot exactRoot_isRoot.1 j.succ
  have heq := congrFun exactRoot_isRoot.2 j.succ
  have hz : Program.jacobian exactRoot 0 j.succ = 0 := by
    fin_cases j <;> simpa [equation, Program.equation, Program.jacobian] using heq
  simpa only [hz] using h

/-- The fixed point lies strictly inside the supplied box.  This is the
strict Banach budget, rather than an inference from rounded coordinates. -/
theorem exactRoot_strict_box (i : Fin 4) :
    |exactRoot i-midpoint i| < halfWidth := by
  have hw : (0 : ℝ) ≤ halfWidth := by norm_num [halfWidth,widthQ]
  have hm : midpoint ∈ RootBox := Exact.Root.BoxContraction.center_mem_box midpoint hw
  have hq : (0 : ℝ) ≤ 4*(derivativeCapQ : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ 4*derivativeCapQ by decide +kernel)
  have hn : ‖exactRoot-midpoint‖ ≤ halfWidth :=
    (Exact.Root.BoxContraction.mem_box_iff_norm hw).mp exactRoot_isRoot.1
  have hd := contractionMap_coordinate_bound exactRoot_isRoot.1 hm i
  have hc := Program.correction_bound i
  have he : contractionMap exactRoot i = exactRoot i := by
    simp only [contractionMap,exactRoot_isRoot.2,Matrix.mulVec_zero,Pi.sub_apply,
      Pi.zero_apply,sub_zero]
  have hm' : |contractionMap midpoint i-midpoint i| ≤ (correctionCapQ : ℝ) := by
    simpa only [contractionMap,Pi.sub_apply,sub_sub_cancel_left,abs_neg,equation]
      using hc
  have hb : (correctionCapQ : ℝ)+4*(derivativeCapQ : ℝ)*halfWidth < halfWidth := by
    change (correctionCapQ : ℝ)+4*(derivativeCapQ : ℝ)*(widthQ : ℝ) < (widthQ : ℝ)
    exact_mod_cast (show correctionCapQ+4*derivativeCapQ*widthQ < widthQ
      by decide +kernel)
  calc
    |exactRoot i-midpoint i| = |contractionMap exactRoot i-midpoint i| := by rw [he]
    _ ≤ |contractionMap exactRoot i-contractionMap midpoint i|+
        |contractionMap midpoint i-midpoint i| := abs_sub_le _ _ _
    _ ≤ 4*(derivativeCapQ : ℝ)*halfWidth+(correctionCapQ : ℝ) :=
      add_le_add (hd.trans (mul_le_mul_of_nonneg_left hn hq)) hm'
    _ < halfWidth := by linarith only [hb]

theorem coordinate_update_mem_box_eventually (j : Fin 4) :
    ∀ᶠ t in nhds (exactRoot j), Function.update exactRoot j t ∈ RootBox := by
  let δ := halfWidth-|exactRoot j-midpoint j|
  have hδ : 0 < δ := sub_pos.mpr (exactRoot_strict_box j)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro t ht i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self]
    have ht' : |t-exactRoot j| < δ := by
      simpa only [Metric.mem_ball,dist_eq_norm,Real.norm_eq_abs] using ht
    have htri := abs_sub_le t (exactRoot j) (midpoint j)
    dsimp [δ] at ht'
    linarith only [htri,ht']
  · simpa only [Function.update_of_ne hi] using exactRoot_isRoot.1 i

end DiskCovering.N23.Root

namespace DiskCovering.N23.Root

/-- The only public small-disk radius: coordinate zero of the fixed true root. -/
noncomputable def Internal.radius : ℝ := Root.exactRoot 0

open DiskCovering.N23.Root.Internal (radius)

theorem radius_pos : 0 < radius := by
  have h := _root_.abs_le.mp (Root.exactRoot_isRoot.1 0)
  have hp : 0 < Root.midpoint 0 - Root.halfWidth := by
    norm_num [Root.midpoint, Root.midpointQ, Root.halfWidth, Root.widthQ]
  change 0 < Root.exactRoot 0
  linarith [h.1]

theorem radius_lt_U : radius < U := by
  have h := _root_.abs_le.mp (Root.exactRoot_isRoot.1 0)
  have hu : Root.midpoint 0 + Root.halfWidth < U := by
    norm_num [Root.midpoint, Root.midpointQ, Root.halfWidth, Root.widthQ,
      U, upperRadiusQ]
  change Root.exactRoot 0 < U
  linarith [h.2]

end DiskCovering.N23.Root
