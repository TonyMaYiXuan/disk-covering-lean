module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.Geometry.Circle
open DiskCovering.Geometry.Basic (blend dot dot_comm orthogonal_decomposition orthogonal_energy orthogonal_inner sqDist_eq sqDist_pos sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vadd vsmul vsub)

/-- The short circular cap bounded by the chord joining two unit points. -/
def CircularCap (a b x : Point) : Prop :=
  inUnitDisk x ∧ dot (vadd a b) a ≤ dot (vadd a b) x

theorem unit_pair_orthogonal {a b : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1) :
    dot (vadd a b) (vsub a b) = 0 := by
  dsimp [dot, vadd, vsub, sqNorm] at *
  nlinarith

theorem unit_pair_norm_sum {a b : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1) :
    sqNorm (vadd a b)+sqNorm (vsub a b) = 4 := by
  dsimp [sqNorm, vadd, vsub] at *
  nlinarith

theorem unit_pair_chord_level {a b : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1) :
    dot (vadd a b) a = sqNorm (vadd a b)/2 := by
  dsimp [dot, sqNorm, vadd] at *
  nlinarith

theorem cap_tangent_bound (n v x : Point) (horth : dot n v = 0)
    (hn : 0 < sqNorm n) (hv : 0 ≤ sqNorm v)
    (hsum : sqNorm n+sqNorm v = 4)
    (hx : sqNorm x ≤ 1) (hcap : sqNorm n/2 ≤ dot n x) :
    |dot v x| ≤ sqNorm v/2 := by
  have he := orthogonal_energy n v x horth
  have hp := mul_le_mul_of_nonneg_left hx (mul_nonneg (le_of_lt hn) hv)
  have hdot : (sqNorm n/2)^2 ≤ (dot n x)^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_left hdot hv
  have ht := congrArg (fun y : ℝ => sqNorm n*sqNorm v*y) hsum
  have hb : sqNorm n*(dot v x)^2 ≤ sqNorm n*((sqNorm v/2)^2) := by
    nlinarith
  have hc : (dot v x)^2 ≤ (sqNorm v/2)^2 := by
    by_contra! hh
    have hpos := mul_pos hn (sub_pos.mpr hh)
    nlinarith
  have ha := abs_nonneg (dot v x)
  have habs := sq_abs (dot v x)
  nlinarith

theorem cap_support_lower (n v c x : Point) (horth : dot n v = 0)
    (hn : 0 < sqNorm n) (hv : 0 < sqNorm v)
    (hsum : sqNorm n+sqNorm v = 4)
    (hx : sqNorm x ≤ 1) (hcap : sqNorm n/2 ≤ dot n x)
    (hcentre : 0 ≤ dot c n) :
    (dot c n-|dot c v|)/2 ≤ dot c x := by
  have ht := cap_tangent_bound n v x horth hn (le_of_lt hv) hsum hx hcap
  have hprod : -(|dot c v| * (sqNorm v/2)) ≤ dot c v*dot v x := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_left hprod (le_of_lt hn)
  have hr := mul_le_mul_of_nonneg_left hcap
    (mul_nonneg (le_of_lt hv) hcentre)
  have he := orthogonal_inner n v c x horth
  rw [dot_comm x n, dot_comm x v] at he
  have hbound : sqNorm n*sqNorm v*((dot c n-|dot c v|)/2) ≤
      sqNorm n*sqNorm v*dot c x := by nlinarith
  by_contra! hh
  have hpos := mul_pos (mul_pos hn hv) (sub_pos.mpr hh)
  nlinarith

theorem unit_pair_disk_normal_positive {a b c : Point} {r : ℝ}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hsmall : r^2 < 1)
    (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2) :
    0 < dot c (vadd a b) := by
  have he : sqDist a c+sqDist b c =
      sqNorm a+sqNorm b+2*sqNorm c-2*dot c (vadd a b) := by
    unfold sqDist sqNorm dot vadd
    ring
  rw [ha, hb] at he
  have := sqNorm_nonneg c
  nlinarith

theorem unit_pair_disk_normal_sq_pos {a b c : Point} {r : ℝ}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hsmall : r^2 < 1)
    (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2) :
    0 < sqNorm (vadd a b) := by
  apply sqNorm_pos
  intro hn
  have hp := unit_pair_disk_normal_positive ha hb hsmall hca hcb
  rw [hn] at hp
  norm_num [dot] at hp

/-- A disk of radius less than one containing the chord endpoints contains
the entire short cap. This algebraic lemma avoids a winding-number or angular
monotonicity assumption. -/
theorem CircularCap.distance_le {a b c x : Point} {r : ℝ}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hsmall : r^2 < 1)
    (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2)
    (hx : CircularCap a b x) : sqDist x c ≤ r^2 := by
  let n := vadd a b
  let v := vsub a b
  have horth := unit_pair_orthogonal ha hb
  have hsum := unit_pair_norm_sum ha hb
  have hlevel := unit_pair_chord_level ha hb
  have hunit := (unitDisk_iff x).mp hx.1
  have hcap : sqNorm n/2 ≤ dot n x := by rw [← hlevel]; exact hx.2
  have hnormal := unit_pair_disk_normal_positive ha hb hsmall hca hcb
  have hn := unit_pair_disk_normal_sq_pos ha hb hsmall hca hcb
  by_cases heq : a = b
  · subst b
    have hp : 1 ≤ dot a x := by
      dsimp [n, vadd, dot, sqNorm] at hcap
      dsimp [sqNorm] at ha
      dsimp [dot]
      nlinarith
    have hzero : sqDist x a ≤ 0 := by
      rw [sqDist_eq, ha, dot_comm x a]
      nlinarith
    have hxa : x = a := by
      by_contra hne
      have := sqDist_pos hne
      linarith
    simpa [hxa] using hca
  · have hv : 0 < sqNorm v := sqDist_pos heq
    have hs := cap_support_lower n v c x horth hn hv hsum hunit hcap (le_of_lt hnormal)
    have hA : sqDist a c = 1+sqNorm c-dot c n-dot c v := by
      have he : sqDist a c = sqNorm a+sqNorm c-dot c n-dot c v := by
        dsimp [n, v, sqDist, sqNorm, dot, vadd, vsub]
        ring
      simpa [ha] using he
    have hB : sqDist b c = 1+sqNorm c-dot c n+dot c v := by
      have he : sqDist b c = sqNorm b+sqNorm c-dot c n+dot c v := by
        dsimp [n, v, sqDist, sqNorm, dot, vadd, vsub]
        ring
      simpa [hb] using he
    rw [hA] at hca
    rw [hB] at hcb
    have hmax : 1+sqNorm c-dot c n+|dot c v| ≤ r^2 := by
      by_cases h : 0 ≤ dot c v
      · simpa [abs_of_nonneg h] using hcb
      · rw [abs_of_neg (lt_of_not_ge h)]
        linarith
    rw [sqDist_eq, dot_comm x c]
    linarith

/-- The chord is exactly the intersection of its supporting line with the
unit disk. Endpoints and the parameter interval are included. -/
theorem exists_blend_of_chord {a b x : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hab : a ≠ b)
    (hn : 0 < sqNorm (vadd a b)) (hx : inUnitDisk x)
    (hline : dot (vadd a b) x = dot (vadd a b) a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = blend t a b := by
  let n := vadd a b
  let v := vsub a b
  have hv : 0 < sqNorm v := sqDist_pos hab
  have ho := unit_pair_orthogonal ha hb
  have hs := unit_pair_norm_sum ha hb
  have hl := unit_pair_chord_level ha hb
  have hnx : dot n x = sqNorm n/2 := hline.trans hl
  have ht := cap_tangent_bound n v x ho hn (le_of_lt hv) hs
    ((unitDisk_iff x).mp hx) (le_of_eq hnx.symm)
  let t := dot v x/sqNorm v+1/2
  have h0 : 0 ≤ t := by
    have hp := mul_le_mul_of_nonneg_right (neg_le_of_abs_le ht) (inv_nonneg.mpr (le_of_lt hv))
    dsimp [t]
    field_simp [ne_of_gt hv] at hp ⊢
    nlinarith
  have h1 : t ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_right (le_of_abs_le ht) (inv_nonneg.mpr (le_of_lt hv))
    dsimp [t]
    field_simp [ne_of_gt hv] at hp ⊢
    nlinarith
  refine ⟨t, h0, h1, (orthogonal_decomposition n v x ho hn hv).trans ?_⟩
  rw [hnx]
  have hhalf : (sqNorm n/2)/sqNorm n = (1/2 : ℝ) := by
    rw [div_right_comm, div_self (show sqNorm n ≠ 0 from ne_of_gt hn)]
  rw [hhalf]
  apply Prod.ext <;> dsimp [vadd, vsmul, blend, n, v, vsub, t] <;> ring

end DiskCovering.Geometry.Circle
