module

public import DiskCovering.N30.Lower.Classification.LimitBoundary
public import DiskCovering.N30.Lower.Classification.FaceStressModel

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.MinimumStress
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_scale vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.LimitDiagram DiskCovering.N30.Lower.Classification.FaceStressModel
open scoped BigOperators Topology Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

abbrev original := M.trace 0

def Q : ℝ := (optimalRadius M.count)⁻¹

def scaled : State (original M).val where
  Q := Q M
  c i := vsmul (Q M) (M.minimizer (Fin.cast (original M).property i))
  w f := vsmul (Q M) (face M.positions (labels (original M) f))
  q i := vsmul (Q M) (pin M.positions (idx (ownerCount (original M)) i))

private theorem positive : 0 < optimalRadius M.count :=
  lt_trans (by norm_num : (0 : ℝ) < 1/5) M.above_fifth

private theorem inverse_gt_one : 1 < Q M := by
  apply (one_lt_inv₀ (positive M)).mpr
  have h : optimalRadius M.count ≤ (original M).val.rho :=
    csInf_le (feasible_bddBelow M.count) ⟨_,sites_cover (original M)⟩
  linarith [((original M).val).rho_half]

private theorem unit_scale (p q : Point) (h : sqDist p q ≤ (optimalRadius M.count)^2) :
    sqDist (vsmul (Q M) p) (vsmul (Q M) q) ≤ 1 := by
  rw [sqDist_scale]
  calc
    _ ≤ (Q M)^2*(optimalRadius M.count)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 := by rw [Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (positive M).ne')]

theorem original_switch (i : Fin (original M).val.B) :
    (shape (original M)).2 (idx (ownerCount (original M)) i) =
    some (Fin.cast (original M).property ((original M).val.boundary.owner i),
      Fin.cast (original M).property ((original M).val.boundary.owner ((original M).val.boundary.next i))) := by
  simp [shape,ownerPair,idx,ownerCount,i.isLt]

theorem admissible : WeakAdmissible (original M).val (scaled M) := by
  obtain ⟨hn, _, hex⟩ := limit_boundary_order M
  obtain ⟨i, hi⟩ : ∃ k : Fin (original M).val.B,
      0 < wedge (ownerCount (original M)) M.positions k := hex
  have hscale (p q : Point) :
      cross (vsmul (Q M) p) (vsmul (Q M) q) = (Q M)^2 * cross p q := by
    dsimp [cross, vsmul]
    ring
  have hc (k : Fin (original M).val.B) :
      cross ((scaled M).q k) ((scaled M).q ((original M).val.boundary.next k)) =
        (Q M)^2 * wedge (ownerCount (original M)) M.positions k := by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary k]
    exact hscale (pin M.positions (idx (ownerCount (original M)) k))
      (pin M.positions (idx (ownerCount (original M)) (finRotate (original M).val.B k)))
  refine ⟨inverse_gt_one M, ?_, ?_, i, ?_⟩
  · intro k
    have hj := (limit_switch M _ _ _ (original_switch M k)).1
    change sqNorm (vsmul (Q M) _) = (Q M)^2
    rw [sqNorm_scale, hj, mul_one]
  · intro k
    calc
      0 ≤ (Q M)^2 * wedge (ownerCount (original M)) M.positions k :=
        mul_nonneg (sq_nonneg _) (hn k)
      _ = _ := (hc k).symm
  · calc
      0 < (Q M)^2 * wedge (ownerCount (original M)) M.positions i :=
        mul_pos (sq_pos_of_pos (inv_pos.mpr (positive M))) hi
      _ = _ := (hc i).symm

theorem rods : ∀ l : Leg (original M).val, (scaled M).row l ≤ 0 := by
  intro l
  rcases l with ⟨f,i,hi⟩ | ⟨i,k⟩
  · let D := original M
    have ht : labels D f ∈ (shape D).1 := Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
    have hmem : Fin.cast D.property i ∈ vertices (labels D f) := by
      rw [← positiveTriangle_vertices f] at hi
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with h|h|h <;> subst i <;> simp [vertices,labels]
    exact sub_nonpos.mpr (unit_scale M _ _ (((limit_contacts M _ ht).2 _ hmem).1))
  · have ht := (limit_switch M _ _ _ (original_switch M i)).2
    cases k
    · exact sub_nonpos.mpr (unit_scale M _ _ ((ht _ (Finset.mem_insert_self _ _)).1))
    · exact sub_nonpos.mpr (unit_scale M _ _ ((ht _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1))

/-- The same frozen labelled disk admits all its face points as independent variables
at the true global minimizer. Any other feasible weakly ordered realization has
at most this inverse radius. -/
theorem no_gain (s : State (original M).val) (h : WeakAdmissible (original M).val s)
    (hrod : ∀ i, s.row i ≤ 0) : s.Q ≤ (scaled M).Q := by
  by_contra! better
  have hf := sufficient_weak (original M).val s h hrod
  have hn := (original M).property
  have hf' : feasible M.count s.Q⁻¹ :=
    (congrArg (fun k : ℕ => feasible k s.Q⁻¹) hn).mp hf
  have lower : optimalRadius M.count ≤ s.Q⁻¹ :=
    csInf_le (feasible_bddBelow _) hf' 
  have hlt := (inv_lt_inv₀ (zero_lt_one.trans h.1) (inv_pos.mpr (positive M))).mpr better
  have he : ((scaled M).Q)⁻¹ = optimalRadius M.count := inv_inv _
  exact (not_lt_of_ge lower) (hlt.trans_eq he)

end
end DiskCovering.N30.Lower.Classification.MinimumStress
