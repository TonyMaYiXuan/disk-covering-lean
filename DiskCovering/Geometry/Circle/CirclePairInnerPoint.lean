module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-!
A true inner intersection from a strict boundary tie.

No physical-circle genericity is required. Two normalized centers have a
unit boundary point q on their bisector strictly inside both radius-R disks.
The two radius-R circle points on that line are explicit. Their average
squared norm is below one; the continuation from the midpoint through q
lies outside the unit disk. The other point therefore lies strictly inside.

With a smaller covering radius sigma<R, this inner point is immediately
assigned to a remaining disk. There is no limiting wedge or closed-union
argument and no change of physical radius.
-/

namespace DiskCovering.Geometry.Circle.CirclePairInnerPoint
open DiskCovering.Geometry.Basic (blend blend_sqNorm sqDist_pos sqNorm unitDisk_iff)

noncomputable section

def midpoint (c d : Point) : Point := blend (1/2 : ℝ) c d

def linePoint (c d q : Point) (t : ℝ) : Point := blend t q (midpoint c d)

def circleParameter (c d q : Point) (R : ℝ) : ℝ :=
  Real.sqrt ((R^2-sqDist c d/4)/sqDist q (midpoint c d))

def innerPoint (c d q : Point) (R : ℝ) : Point :=
  linePoint c d q (-(circleParameter c d q R))

def outerPoint (c d q : Point) (R : ℝ) : Point :=
  linePoint c d q (circleParameter c d q R)

theorem blend_sqDist (t : ℝ) (p q c : Point) :
    sqDist (blend t p q) c = t*sqDist p c+(1-t)*sqDist q c-t*(1-t)*sqDist p q := by
  unfold sqDist blend
  ring

theorem midpoint_distance (c d : Point) :
    sqDist (midpoint c d) c = sqDist c d/4 ∧
    sqDist (midpoint c d) d = sqDist c d/4 := by
  constructor <;> unfold midpoint blend sqDist <;> ring

theorem midpoint_sqNorm (c d : Point) :
    sqNorm (midpoint c d) = (sqNorm c+sqNorm d)/2-sqDist c d/4 := by
  unfold midpoint
  rw [blend_sqNorm]
  ring

theorem bisector_pythagoras {c d q : Point}
    (heq : sqDist q c = sqDist q d) :
    sqDist q c = sqDist q (midpoint c d)+sqDist c d/4 := by
  have hid : sqDist q c+sqDist q d =
      2*sqDist q (midpoint c d)+sqDist c d/2 := by
    unfold midpoint blend sqDist
    ring
  linarith

theorem linePoint_distances {c d q : Point}
    (heq : sqDist q c = sqDist q d) (t : ℝ) :
    sqDist (linePoint c d q t) c = t^2*sqDist q (midpoint c d)+sqDist c d/4 ∧
    sqDist (linePoint c d q t) d = t^2*sqDist q (midpoint c d)+sqDist c d/4 := by
  have hp := bisector_pythagoras heq
  have hm := midpoint_distance c d
  constructor
  · unfold linePoint
    rw [blend_sqDist, hp, hm.1]
    ring
  · unfold linePoint
    rw [blend_sqDist, ← heq, hp, hm.2]
    ring

/-- The explicit physical circle intersection lies strictly inside the unit
disk. All assumptions concern the actual centers, the actual boundary tie,
and the fixed target radius. -/
theorem innerPoint_properties {c d q : Point} {R : ℝ}
    (hc : sqNorm c < 1-R^2) (hd : sqNorm d < 1-R^2)
    (hq : sqNorm q = 1) (heq : sqDist q c = sqDist q d)
    (hstrict : sqDist q c < R^2) :
    sqNorm (innerPoint c d q R) < 1 ∧
    sqDist (innerPoint c d q R) c = R^2 ∧
    sqDist (innerPoint c d q R) d = R^2 := by
  let m := midpoint c d
  let Q := sqDist q m
  let D := sqDist c d
  let L := circleParameter c d q R
  have hD0 : 0 ≤ D := by dsimp [D, sqDist]; positivity
  have hmEq : sqNorm m = (sqNorm c+sqNorm d)/2-D/4 := midpoint_sqNorm c d
  have hm1 : sqNorm m < 1 := by nlinarith [hmEq, sq_nonneg R]
  have hqm : q ≠ m := by
    intro hsame
    rw [hsame] at hq
    linarith
  have hQ0 : 0 < Q := sqDist_pos hqm
  have hQne : Q ≠ 0 := ne_of_gt hQ0
  have hp : sqDist q c = Q+D/4 := bisector_pythagoras heq
  have hnum : 0 < R^2-D/4 := by linarith
  have hdiv : 0 ≤ (R^2-D/4)/Q := (div_pos hnum hQ0).le
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L^2 = (R^2-D/4)/Q := Real.sq_sqrt hdiv
  have hLQ : L^2*Q = R^2-D/4 := (eq_div_iff hQne).mp hLsq
  have hL1 : 1 < L := by
    have hdiv1 : 1 < (R^2-D/4)/Q := (lt_div_iff₀ hQ0).2 (by linarith [hp])
    nlinarith [hLsq]
  have hsum : sqNorm (linePoint c d q L)+sqNorm (linePoint c d q (-L)) =
      2*sqNorm m+2*L^2*Q := by
    unfold linePoint
    rw [blend_sqNorm, blend_sqNorm]
    change L*sqNorm q+(1-L)*sqNorm m-L*(1-L)*Q+
      ((-L)*sqNorm q+(1-(-L))*sqNorm m-(-L)*(1-(-L))*Q) = _
    ring
  have houtId : sqNorm (linePoint c d q L)-1 =
      (L-1)*(1-sqNorm m)+L*(L-1)*Q := by
    unfold linePoint
    rw [blend_sqNorm, hq]
    change L*1+(1-L)*sqNorm m-L*(1-L)*Q-1 = _
    ring
  have hout : 1 < sqNorm (linePoint c d q L) := by
    have hfirst := mul_pos (sub_pos.mpr hL1) (sub_pos.mpr hm1)
    have hsecond : 0 ≤ L*(L-1)*Q := by positivity
    linarith [houtId]
  have hsumlt : sqNorm (linePoint c d q L)+sqNorm (linePoint c d q (-L)) < 2 := by
    rw [hsum]
    nlinarith [hLQ, hmEq]
  have hin : sqNorm (innerPoint c d q R) < 1 := by
    change sqNorm (linePoint c d q (-L)) < 1
    linarith
  have hdist := linePoint_distances heq (-L)
  have hleft : sqDist (innerPoint c d q R) c = R^2 := by
    change sqDist (linePoint c d q (-L)) c = R^2
    rw [hdist.1]
    change (-L)^2*Q+D/4 = R^2
    nlinarith [hLQ]
  have hright : sqDist (innerPoint c d q R) d = R^2 := by
    change sqDist (linePoint c d q (-L)) d = R^2
    rw [hdist.2]
    change (-L)^2*Q+D/4 = R^2
    nlinarith [hLQ]
  exact ⟨hin, hleft, hright⟩

/-- An actual smaller-radius cover assigns the physical intersection to
the complement of the boundary family, directly at the point itself. -/
theorem strict_cover_assigns_complement {n : ℕ} {centers : Fin n → Point}
    {sigma R : ℝ} (hc : covers n centers sigma) (hsR : sigma < R)
    (selected : Finset (Fin n)) {i j : Fin n} (_hij : i ≠ j)
    {p : Point} (hunit : sqNorm p < 1)
    (hpi : sqDist p (centers i) = R^2) (hpj : sqDist p (centers j) = R^2)
    (hother : ∀ k ∈ selected, k ≠ i → k ≠ j → R^2 < sqDist p (centers k)) :
    ∃ k : Fin n, k ∉ selected ∧ sqDist p (centers k) ≤ sigma^2 := by
  classical
  have hR0 : 0 < R := hc.1.trans_lt hsR
  have hsq : sigma^2 < R^2 := by
    have hprod := mul_pos (sub_pos.mpr hsR) (show 0 < R+sigma by linarith [hc.1])
    nlinarith
  obtain ⟨k, hk⟩ := hc.2 p ((unitDisk_iff p).mpr hunit.le)
  refine ⟨k, ?_, hk⟩
  intro hselected
  by_cases hki : k = i
  · subst k
    linarith [hpi]
  by_cases hkj : k = j
  · subst k
    linarith [hpj]
  exact (not_lt_of_ge (hk.trans hsq.le)) (hother k hselected hki hkj)

end
end DiskCovering.Geometry.Circle.CirclePairInnerPoint
