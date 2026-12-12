module

public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-!
An antisymmetric angular edge weight that is defined even for edges through
the origin. Collinear edges have weight zero. This convention is needed only
before opposite internal face occurrences are cancelled; the final supported
boundary will have no point at the origin.

Every positively oriented nondegenerate triangle has nonnegative total
weight. If its closed triangle contains zero, its weight is strictly positive.
The latter includes zero on an edge or at a vertex, so no unstated generic
position condition relative to the prescribed origin is required.
-/

namespace DiskCovering.N15.Lower.Classification.SignedAngle
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Rod (orient)
open Geometry.Basic (InTriangle cross dot vsmul vsub)

open Geometry.Basic.VectorAngle
noncomputable section

def weight (u v : Point) : ℝ :=
  if 0 < cross u v then angle u v
  else if cross u v < 0 then -angle u v else 0

theorem cross_swap (u v : Point) : cross v u = -cross u v := by
  unfold cross
  ring

theorem weight_of_pos {u v : Point} (h : 0 < cross u v) :
    weight u v = angle u v := by simp [weight,h]

theorem weight_of_neg {u v : Point} (h : cross u v < 0) :
    weight u v = -angle u v := by simp [weight,h,not_lt.mpr h.le]

theorem weight_of_zero {u v : Point} (h : cross u v = 0) : weight u v = 0 := by
  simp [weight,h]

theorem weight_swap (u v : Point) : weight v u = -weight u v := by
  rcases lt_trichotomy (cross u v) 0 with h | h | h
  · have h' : 0 < cross v u := by rw [cross_swap]; linarith
    rw [weight_of_neg h,weight_of_pos h',angle_symm]
    ring
  · have h' : cross v u = 0 := by rw [cross_swap,h,neg_zero]
    rw [weight_of_zero h,weight_of_zero h']
    ring
  · have h' : cross v u < 0 := by rw [cross_swap]; linarith
    rw [weight_of_pos h,weight_of_neg h',angle_symm]

theorem weight_nonneg {u v : Point} (h : 0 ≤ cross u v) : 0 ≤ weight u v := by
  rcases lt_or_eq_of_le h with h | h
  · rw [weight_of_pos h]
    exact (angle_mem_Icc u v).1
  · simpa only [weight_of_zero h.symm] using (le_refl (0 : ℝ))

theorem weight_pos {u v : Point} (h : 0 < cross u v) : 0 < weight u v := by
  rw [weight_of_pos h]
  exact (angle_pos_lt_pi_of_cross_pos h).1

theorem angle_scale_left (s : ℝ) (hs : 0 < s) (u v : Point) :
    angle (vsmul s u) v = angle u v := by
  have hd : dot (vsmul s u) v = s*dot u v := by unfold dot vsmul; ring
  unfold angle
  rw [hd,length_vsmul_nonneg s u hs.le]
  congr 1
  rw [mul_assoc,mul_div_mul_left _ _ (ne_of_gt hs)]

/-- A common nonzero transverse determinant fixes the positive ratio of
two collinear rays. This proof never chooses a coordinate axis. -/
theorem same_ray_of_transverse_cross {u v w : Point}
    (huv : cross u v = 0) (hprod : 0 < cross u w * cross v w) :
    ∃ s : ℝ, 0 < s ∧ u = vsmul s v := by
  have hvw : cross v w ≠ 0 := by
    intro h
    rw [h,mul_zero] at hprod
    exact (lt_irrefl 0) hprod
  let s := cross u w / cross v w
  have hs : 0 < s := by
    rcases (mul_pos_iff.mp hprod) with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  refine ⟨s,hs,?_⟩
  apply Prod.ext
  · change u.1 = s*v.1
    dsimp [s]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hvw).mpr
    have hid : u.1*cross v w-v.1*cross u w = -w.1*cross u v := by
      unfold cross
      ring
    simp only [huv,mul_zero] at hid
    nlinarith
  · change u.2 = s*v.2
    dsimp [s]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hvw).mpr
    have hid : u.2*cross v w-v.2*cross u w = -w.2*cross u v := by
      unfold cross
      ring
    simp only [huv,mul_zero] at hid
    nlinarith

theorem angle_eq_of_collinear_transverse {u v w : Point}
    (huv : cross u v = 0) (hprod : 0 < cross u w * cross v w) :
    angle u w = angle v w := by
  obtain ⟨s,hs,h⟩ := same_ray_of_transverse_cross huv hprod
  rw [h,angle_scale_left s hs]

def triangleWeight (a b c : Point) : ℝ := weight a b+weight b c+weight c a

theorem triangleWeight_cyclic (a b c : Point) :
    triangleWeight a b c = triangleWeight b c a := by
  unfold triangleWeight
  ring

theorem triangleWeight_two_pos {a b c : Point}
    (hab : 0 < cross a b) (hbc : 0 < cross b c) (hca : cross c a < 0) :
    triangleWeight a b c = 0 := by
  have hac : 0 < cross a c := by rw [cross_swap c a]; linarith
  have hadd := angle_add_of_cross_pos hab hbc hac
  unfold triangleWeight
  rw [weight_of_pos hab,weight_of_pos hbc,weight_of_neg hca,angle_symm c a]
  linarith

theorem triangleWeight_two_neg {a b c : Point}
    (hab : cross a b < 0) (hbc : cross b c < 0) (hca : 0 < cross c a) :
    triangleWeight a b c = 0 := by
  have hba : 0 < cross b a := by rw [cross_swap a b]; linarith
  have hcb : 0 < cross c b := by rw [cross_swap b c]; linarith
  have hadd := angle_add_of_cross_pos hcb hba hca
  unfold triangleWeight
  rw [weight_of_neg hab,weight_of_neg hbc,weight_of_pos hca]
  rw [angle_symm c b,angle_symm b a] at hadd
  linarith

theorem triangleWeight_nonneg_of_cross_nonneg {a b c : Point}
    (hab : 0 ≤ cross a b) (hbc : 0 ≤ cross b c) (hca : 0 ≤ cross c a) :
    0 ≤ triangleWeight a b c :=
  add_nonneg (add_nonneg (weight_nonneg hab) (weight_nonneg hbc)) (weight_nonneg hca)

private theorem triangleWeight_nonneg_zero_first {a b c : Point}
    (hab : cross a b = 0)
    (harea : 0 < cross a b+cross b c+cross c a) :
    0 ≤ triangleWeight a b c := by
  by_cases hbc : 0 ≤ cross b c
  · by_cases hca : 0 ≤ cross c a
    · exact triangleWeight_nonneg_of_cross_nonneg hab.ge hbc hca
    · have hcan : cross c a < 0 := lt_of_not_ge hca
      have hbcp : 0 < cross b c := by rw [hab] at harea; linarith
      have hac : 0 < cross a c := by rw [cross_swap c a]; linarith
      have heq := angle_eq_of_collinear_transverse hab (mul_pos hac hbcp)
      unfold triangleWeight
      rw [weight_of_zero hab,weight_of_pos hbcp,weight_of_neg hcan,angle_symm c a]
      linarith
  · have hbcn : cross b c < 0 := lt_of_not_ge hbc
    have hcap : 0 < cross c a := by rw [hab] at harea; linarith
    have hac : cross a c < 0 := by rw [cross_swap c a]; linarith
    have heq := angle_eq_of_collinear_transverse hab (mul_pos_of_neg_of_neg hac hbcn)
    unfold triangleWeight
    rw [weight_of_zero hab,weight_of_neg hbcn,weight_of_pos hcap,angle_symm c a]
    linarith

/-- Positively oriented triangles never contribute negative angular weight,
including collinear rays and zero-valued vertices relative to the origin. -/
theorem triangleWeight_nonneg {a b c : Point}
    (harea : 0 < cross (vsub b a) (vsub c a)) :
    0 ≤ triangleWeight a b c := by
  have ha : 0 < cross a b+cross b c+cross c a := by
    have hid : cross (vsub b a) (vsub c a) = cross a b+cross b c+cross c a := by
      unfold cross vsub
      ring
    rwa [hid] at harea
  by_cases hab0 : cross a b = 0
  · exact triangleWeight_nonneg_zero_first hab0 ha
  by_cases hbc0 : cross b c = 0
  · rw [triangleWeight_cyclic]
    exact triangleWeight_nonneg_zero_first hbc0 (by linarith)
  by_cases hca0 : cross c a = 0
  · rw [triangleWeight_cyclic,triangleWeight_cyclic b c a]
    exact triangleWeight_nonneg_zero_first hca0 (by linarith)
  rcases lt_or_gt_of_ne hab0 with hab | hab <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hbc <;>
    rcases lt_or_gt_of_ne hca0 with hca | hca
  · linarith
  · simpa only [triangleWeight_two_neg hab hbc hca] using (le_refl (0 : ℝ))
  · have he : triangleWeight a b c = 0 := by
      rw [triangleWeight_cyclic,triangleWeight_cyclic b c a,
        triangleWeight_two_neg hca hab hbc]
    simpa only [he] using (le_refl (0 : ℝ))
  · have he : triangleWeight a b c = 0 := by
      rw [triangleWeight_cyclic,triangleWeight_two_pos hbc hca hab]
    simpa only [he] using (le_refl (0 : ℝ))
  · have he : triangleWeight a b c = 0 := by
      rw [triangleWeight_cyclic,triangleWeight_two_neg hbc hca hab]
    simpa only [he] using (le_refl (0 : ℝ))
  · have he : triangleWeight a b c = 0 := by
      rw [triangleWeight_cyclic,triangleWeight_cyclic b c a,
        triangleWeight_two_pos hca hab hbc]
    simpa only [he] using (le_refl (0 : ℝ))
  · simpa only [triangleWeight_two_pos hab hbc hca] using (le_refl (0 : ℝ))
  · exact triangleWeight_nonneg_of_cross_nonneg hab.le hbc.le hca.le

/-- Closed containment suffices. If zero is on a side, that side has weight
zero and the other two have a positive total; if it is a vertex, the opposite
edge contributes the positive vertex angle. -/
theorem triangleWeight_pos_of_origin {a b c : Point}
    (harea : 0 < cross (vsub b a) (vsub c a))
    (hzero : InTriangle a b c (0,0)) : 0 < triangleWeight a b c := by
  have hh := (Geometry.Rod.InTriangle.halfplanes (hp := hzero)) harea
  have horient (u v : Point) : orient u v (0,0) = cross u v := by
    unfold orient cross vsub
    ring
  simp only [horient] at hh
  have ha : 0 < cross a b+cross b c+cross c a := by
    have hid : cross (vsub b a) (vsub c a) = cross a b+cross b c+cross c a := by
      unfold cross vsub
      ring
    rwa [hid] at harea
  have hab := weight_nonneg hh.1
  have hbc := weight_nonneg hh.2.1
  have hca := weight_nonneg hh.2.2
  have hex : 0 < cross a b ∨ 0 < cross b c ∨ 0 < cross c a := by
    by_contra! h
    linarith [h.1,h.2.1,h.2.2]
  rcases hex with h | h | h
  · have hp := weight_pos h
    unfold triangleWeight
    linarith
  · have hp := weight_pos h
    unfold triangleWeight
    linarith
  · have hp := weight_pos h
    unfold triangleWeight
    linarith

theorem inTriangle_swap_last {a b c p : Point}
    (h : InTriangle a b c p) : InTriangle a c b p := by
  obtain ⟨w,hw,hs,hx,hy⟩ := h
  refine ⟨![w 0,w 2,w 1],?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa using hw 0
    · simpa using hw 2
    · simpa using hw 1
  · simp [Fin.sum_univ_succ] at hs ⊢
    linarith
  · simp [Fin.sum_univ_succ] at hx ⊢
    linarith
  · simp [Fin.sum_univ_succ] at hy ⊢
    linarith

end
end DiskCovering.N15.Lower.Classification.SignedAngle
