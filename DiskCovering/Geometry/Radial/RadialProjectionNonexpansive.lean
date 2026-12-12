module

public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

/-!
The two-point form of radial projection.  `Projection.lean` proves the
one-point inequality used to normalize a covering.  The barrier argument
needs to move BOTH the point on the barrier and its covering center.
All norms and distances below are the Euclidean quantities from `Plane`.
-/

namespace DiskCovering.Geometry.Radial
open DiskCovering.Geometry.Basic (length length_nonneg length_sq radialProjection radialProjection_distance_le sqNorm sqNorm_scale unitDisk_iff vsmul)

noncomputable section

theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

theorem radialProjection_eq_self {p : Point} (hp : length p ≤ 1) :
    radialProjection p = p := by
  simp [radialProjection, not_lt.mpr hp]

theorem radialProjection_nonexpansive (p q : Point) :
    sqDist (radialProjection p) (radialProjection q) ≤ sqDist p q := by
  by_cases hp : length p ≤ 1
  · rw [radialProjection_eq_self hp]
    apply radialProjection_distance_le
    apply (unitDisk_iff p).mpr
    nlinarith [length_sq p, length_nonneg p]
  by_cases hq : length q ≤ 1
  · rw [radialProjection_eq_self hq]
    have hqDisk : inUnitDisk q := by
      apply (unitDisk_iff q).mpr
      nlinarith [length_sq q, length_nonneg q]
    have h := radialProjection_distance_le p q hqDisk
    simpa only [sqDist_swap q] using h
  have hp1 : 1 < length p := lt_of_not_ge hp
  have hq1 : 1 < length q := lt_of_not_ge hq
  let a := length p
  let b := length q
  let u := vsmul (1/a) p
  let v := vsmul (1/b) q
  have ha : 1 < a := hp1
  have hb : 1 < b := hq1
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans (by norm_num) ha)
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans (by norm_num) hb)
  have hu : sqNorm u = 1 := by
    dsimp [u]
    rw [sqNorm_scale, ← length_sq p]
    change (1/a)^2*a^2 = 1
    field_simp [ha0]
  have hv : sqNorm v = 1 := by
    dsimp [v]
    rw [sqNorm_scale, ← length_sq q]
    change (1/b)^2*b^2 = 1
    field_simp [hb0]
  have hpRep : p = vsmul a u := by
    ext <;> dsimp [u, vsmul] <;> field_simp [ha0]
  have hqRep : q = vsmul b v := by
    ext <;> dsimp [v, vsmul] <;> field_simp [hb0]
  have hidentity : sqDist p q = (a-b)^2 + a*b*sqDist u v := by
    rw [hpRep, hqRep]
    have hid : sqDist (vsmul a u) (vsmul b v) - ((a-b)^2+a*b*sqDist u v) =
        (a^2-a*b)*(sqNorm u-1)+(b^2-a*b)*(sqNorm v-1) := by
      unfold sqDist vsmul sqNorm
      ring
    rw [hu, hv] at hid
    linarith
  have hd : 0 ≤ sqDist u v := by unfold sqDist; positivity
  have hab : 1 ≤ a*b := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hab hd
  have hprojP : radialProjection p = u := by simp [radialProjection, hp1, u, a]
  have hprojQ : radialProjection q = v := by simp [radialProjection, hq1, v, b]
  rw [hprojP, hprojQ, hidentity]
  nlinarith [sq_nonneg (a-b)]

/-- Euclidean projection onto the closed disk of radius L. -/
def radialProjectionAt (L : ℝ) (p : Point) : Point :=
  vsmul L (radialProjection (vsmul (1/L) p))

theorem sqDist_vsmul (a : ℝ) (p q : Point) :
    sqDist (vsmul a p) (vsmul a q) = a^2*sqDist p q := by
  unfold sqDist vsmul
  ring

theorem length_vsmul_nonneg (a : ℝ) (p : Point) (ha : 0 ≤ a) :
    length (vsmul a p) = a*length p := by
  have hs := length_sq (vsmul a p)
  rw [sqNorm_scale, ← length_sq p] at hs
  have hp := length_nonneg p
  have hscaled := length_nonneg (vsmul a p)
  have hprod : 0 ≤ a*length p := mul_nonneg ha hp
  nlinarith [sq_nonneg (length (vsmul a p)-a*length p)]

theorem length_radialProjection (p : Point) :
    length (radialProjection p)=min (length p) 1 := by
  by_cases hp : 1<length p
  · rw [radialProjection,ite_eq_left hp,length_vsmul_nonneg _ _ (by positivity)]
    rw [min_eq_right hp.le]
    have hp0 : length p ≠ 0 := ne_of_gt (by linarith)
    field_simp [hp0]
  · rw [radialProjection,ite_eq_right hp,min_eq_left (le_of_not_gt hp)]

theorem radialProjectionAt_rescale {L : ℝ} (hL : 0<L) (p : Point) :
    vsmul (1/L) (radialProjectionAt L p)=radialProjection (vsmul (1/L) p) := by
  ext <;> simp [radialProjectionAt,vsmul] <;> field_simp [hL.ne']

theorem radialProjectionAt_nonexpansive {L : ℝ} (hL : 0 < L) (p q : Point) :
    sqDist (radialProjectionAt L p) (radialProjectionAt L q) ≤ sqDist p q := by
  unfold radialProjectionAt
  rw [sqDist_vsmul]
  have h := mul_le_mul_of_nonneg_left
    (radialProjection_nonexpansive (vsmul (1/L) p) (vsmul (1/L) q))
    (sq_nonneg L)
  rw [sqDist_vsmul] at h
  have he : L^2*((1/L)^2*sqDist p q) = sqDist p q := by
    field_simp [ne_of_gt hL]
  exact he ▸ h

theorem radialProjectionAt_ray {L t : ℝ} {u : Point}
    (hL : 0 < L) (ht : L ≤ t) (hu : sqNorm u = 1) :
    radialProjectionAt L (vsmul t u) = vsmul L u := by
  have hlen : length u = 1 := by
    have h := length_sq u
    nlinarith [length_nonneg u]
  have ht0 : 0 ≤ t := hL.le.trans ht
  have hLn : L ≠ 0 := ne_of_gt hL
  have hv : vsmul (1/L) (vsmul t u) = vsmul (t/L) u := by
    ext <;> simp [vsmul] <;> ring
  have hratio : 1 ≤ t/L := (le_div_iff₀ hL).mpr (by simpa using ht)
  have hnorm : length (vsmul (t/L) u) = t/L := by
    rw [length_vsmul_nonneg _ _ (by positivity), hlen, mul_one]
  unfold radialProjectionAt
  rw [hv]
  by_cases hlt : 1 < t/L
  · rw [radialProjection, hnorm, ite_eq_left hlt]
    have htn : t ≠ 0 := ne_of_gt (hL.trans_le ht)
    ext <;> simp [vsmul] <;> field_simp [hLn, htn] <;> simp
  · have he : t/L = 1 := le_antisymm (le_of_not_gt hlt) hratio
    rw [radialProjection, hnorm, ite_eq_right hlt, he]
    simp [vsmul]


end
end DiskCovering.Geometry.Radial
