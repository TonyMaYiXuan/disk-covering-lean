module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.Geometry.Basic

def vadd (p q : Point) : Point := (p.1+q.1, p.2+q.2)
def blend (a : ℝ) (p q : Point) : Point :=
  (a*p.1+(1-a)*q.1, a*p.2+(1-a)*q.2)
def cross (p q : Point) : ℝ := p.1*q.2-p.2*q.1

theorem dot_comm (p q : Point) : dot p q = dot q p := by unfold dot; ring
theorem dot_self (p : Point) : dot p p = sqNorm p := by unfold dot sqNorm; ring
theorem sqDist_eq (p q : Point) : sqDist p q = sqNorm p+sqNorm q-2*dot p q := by
  unfold sqDist sqNorm dot
  ring
theorem unitDisk_iff (p : Point) : inUnitDisk p ↔ sqNorm p ≤ 1 := by
  simp [inUnitDisk, sqDist, sqNorm]

theorem sqNorm_eq_zero_iff (p : Point) : sqNorm p = 0 ↔ p = (0,0) := by
  constructor
  · intro h
    have hx : p.1^2 = 0 := by have := sq_nonneg p.2; dsimp [sqNorm] at h; nlinarith
    have hy : p.2^2 = 0 := by have := sq_nonneg p.1; dsimp [sqNorm] at h; nlinarith
    exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)
  · rintro rfl
    norm_num [sqNorm]

theorem sqNorm_pos (p : Point) (h : p ≠ (0,0)) : 0 < sqNorm p :=
  lt_of_le_of_ne (sqNorm_nonneg p) (fun hz => h ((sqNorm_eq_zero_iff p).mp hz.symm))

theorem sqDist_pos {p q : Point} (h : p ≠ q) : 0 < sqDist p q := by
  have hs : vsub p q ≠ (0,0) := by
    intro he
    apply h
    apply Prod.ext
    · exact sub_eq_zero.mp (congrArg Prod.fst he)
    · exact sub_eq_zero.mp (congrArg Prod.snd he)
  exact sqNorm_pos (vsub p q) hs

theorem blend_sqNorm (a : ℝ) (p q : Point) :
    sqNorm (blend a p q) = a*sqNorm p+(1-a)*sqNorm q-a*(1-a)*sqDist p q := by
  unfold sqNorm blend sqDist
  ring

theorem blend_inUnitDisk {a : ℝ} {p q : Point} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : inUnitDisk p) (hq : inUnitDisk q) : inUnitDisk (blend a p q) := by
  rw [unitDisk_iff, blend_sqNorm]
  have hp' := (unitDisk_iff p).mp hp
  have hq' := (unitDisk_iff q).mp hq
  have hd : 0 ≤ sqDist p q := sqNorm_nonneg (vsub p q)
  have h1 := mul_le_mul_of_nonneg_left hp' ha
  have h2 := mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr ha1)
  have h3 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1)) hd
  nlinarith

theorem blend_distance_difference (a : ℝ) (p q c d : Point) :
    sqDist (blend a p q) c-sqDist (blend a p q) d =
      a*(sqDist p c-sqDist p d)+(1-a)*(sqDist q c-sqDist q d) := by
  unfold sqDist blend
  ring

theorem blend_linear (a : ℝ) (p q n : Point) :
    dot n (blend a p q) = a*dot n p+(1-a)*dot n q := by
  unfold dot blend
  ring

theorem orthogonal_energy (n v x : Point) (h : dot n v = 0) :
    sqNorm v*(dot n x)^2+sqNorm n*(dot v x)^2 = sqNorm n*sqNorm v*sqNorm x := by
  have hi : sqNorm v*(dot n x)^2+sqNorm n*(dot v x)^2 -
      sqNorm n*sqNorm v*sqNorm x =
      2*dot n v*dot n x*dot v x-(dot n v)^2*sqNorm x := by
    unfold sqNorm dot
    ring
  rw [h] at hi
  nlinarith

theorem orthogonal_inner (n v c x : Point) (h : dot n v = 0) :
    sqNorm v*dot c n*dot x n+sqNorm n*dot c v*dot x v =
      sqNorm n*sqNorm v*dot c x := by
  have hi : sqNorm v*dot c n*dot x n+sqNorm n*dot c v*dot x v -
      sqNorm n*sqNorm v*dot c x =
      dot n v*(dot c n*dot x v+dot c v*dot x n)-(dot n v)^2*dot c x := by
    unfold sqNorm dot
    ring
  rw [h] at hi
  nlinarith

theorem orthogonal_decomposition (n v x : Point) (h : dot n v = 0)
    (hn : 0 < sqNorm n) (hv : 0 < sqNorm v) :
    x = vadd (vsmul (dot n x/sqNorm n) n) (vsmul (dot v x/sqNorm v) v) := by
  have hx : sqNorm v*dot n x*n.1+sqNorm n*dot v x*v.1 -
      sqNorm n*sqNorm v*x.1 =
      dot n v*((n.1*v.1-n.2*v.2)*x.1+(n.1*v.2+n.2*v.1)*x.2) := by
    unfold sqNorm dot
    ring
  have hy : sqNorm v*dot n x*n.2+sqNorm n*dot v x*v.2 -
      sqNorm n*sqNorm v*x.2 =
      dot n v*((n.1*v.2+n.2*v.1)*x.1+(n.2*v.2-n.1*v.1)*x.2) := by
    unfold sqNorm dot
    ring
  rw [h, zero_mul] at hx hy
  apply Prod.ext <;> dsimp [vadd, vsmul]
  · field_simp [ne_of_gt hn, ne_of_gt hv]
    nlinarith [hx]
  · field_simp [ne_of_gt hn, ne_of_gt hv]
    nlinarith [hy]

end DiskCovering.Geometry.Basic
