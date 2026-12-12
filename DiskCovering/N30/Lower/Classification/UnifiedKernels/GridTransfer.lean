module

public import DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.GridTransfer
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vsub)

open Geometry.Circle.HarmonicCircleMass Geometry.Wheel.PolarChordDistance Geometry.Basic.SignedAngle
noncomputable section

private theorem norm_to_origin (p : Point) : length (vsub p (0,0)) = length p := by
  simp [vsub]

private theorem axis_length {t : ℝ} (ht : 0 ≤ t) : length (t, 0) = t := by
  simp [length, sqNorm, Real.sqrt_sq ht]

private theorem same_side_gap {p q : Point} (hp : 0 < p.1) (hq : 0 < q.1) (hy : p.2 = q.2) :
    -(Real.pi/2) ≤ axisPhase p - axisPhase q ∧ axisPhase p - axisPhase q ≤ Real.pi/2 := by
  have a := axisPhase_mem p
  have b := axisPhase_mem q
  by_cases positive : 0 ≤ p.2
  · have u : 0 ≤ axisPhase p := Real.arctan_nonneg.mpr (div_nonneg positive hp.le)
    have v : 0 ≤ axisPhase q := Real.arctan_nonneg.mpr (div_nonneg (hy ▸ positive) hq.le)
    constructor <;> linarith only [a.2, b.2, u, v]
  · have u : axisPhase p < 0 := lt_of_not_ge (fun h =>
      (div_neg_of_neg_of_pos (lt_of_not_ge positive) hp).not_ge (Real.arctan_nonneg.mp h))
    have v : axisPhase q < 0 := lt_of_not_ge (fun h =>
      (div_neg_of_neg_of_pos (hy ▸ lt_of_not_ge positive) hq).not_ge (Real.arctan_nonneg.mp h))
    constructor <;> linarith only [a.1, b.1, u, v]

private theorem disk_equation {p : Point} (hp : 0 < p.1) (θ : ℝ) :
    sqDist p (polarPoint 1 θ) =
      (length p)^2 + 1 - 2 * length p * Real.cos (θ-axisPhase p) := by
  have pairing := congrArg (fun q => dot q (polarPoint 1 θ)) (axisPhase_rep hp)
  change dot p (polarPoint 1 θ) = dot (polarPoint (length p) (axisPhase p)) (polarPoint 1 θ) at pairing
  rw [dot_polarPoint] at pairing
  rw [sqDist_eq, ← length_sq, sqNorm_polarPoint, pairing]
  ring

/-- Moving the shell inward along the positive axis enlarges its footprint on the same actual
test circle centered at X. The two extremal eccentricities will have independent realizations. -/
theorem move_in {b c E t u : ℝ} {X : Point} (hc : 0 < c) (hE : 0 ≤ E)
    (hX : sqNorm X ≤ E^2) (density : 0 ≤ densityMinimum b c E)
    (outside : 1+E < u) (order : u ≤ t) (near : length (vsub (t,0) X) ≤ 2) :
    capMass b c t (length (vsub (t,0) X)) (sqNorm X) ≤
      capMass b c u (length (vsub (u,0) X)) (sqNorm X) ∧
      0 < length (vsub (u,0) X) ∧ length (vsub (u,0) X) ≤ 2 := by
  let p := vsub (t,0) X
  let q := vsub (u,0) X
  have xu : X.1 ≤ E := by
    by_contra! bad
    have prod := mul_pos (sub_pos.mpr bad) (show 0 < X.1+E by linarith only [hE,bad])
    dsimp [sqNorm] at hX
    nlinarith only [hX,prod,sq_nonneg X.2]
  have ut : 0 < u := by linarith
  have hp : 0 < p.1 := by change 0 < t-X.1; linarith only [xu, outside, order]
  have hq : 0 < q.1 := by change 0 < u-X.1; linarith only [xu, outside]
  have len {v : Point} (hv : 0 < v.1) : 0 < length v := by
    apply Real.sqrt_pos.mpr
    dsimp [sqNorm]
    nlinarith only [sq_pos_of_pos hv, sq_nonneg v.2]
  have lp := len hp
  have lq := len hq
  have lelen : length q ≤ length p := by
    have nn := mul_nonneg (sub_nonneg.mpr order)
      (show 0 ≤ t+u-2*X.1 by linarith only [xu, outside, order])
    have squares : sqNorm q ≤ sqNorm p := by
      dsimp [q,p,vsub,sqNorm]
      nlinarith only [nn]
    by_contra! bad
    nlinarith only [squares, length_sq p, length_sq q,
      mul_pos (sub_pos.mpr bad) (add_pos lp lq)]
  have qnear : length q ≤ 2 := lelen.trans near
  let a := Real.arccos (length p/2)
  let d := Real.arccos (length q/2)
  have a0 : 0 ≤ a := Real.arccos_nonneg _
  have ah : a ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr (div_nonneg lp.le (by norm_num))
  have ac : Real.cos a = length p/2 := Real.cos_arccos (by linarith only [lp]) (by linarith only [near])
  obtain ⟨gapL,gapR⟩ := same_side_gap hp hq (by rfl)
  have inward (θ : ℝ) : sqDist q (polarPoint 1 θ) ≤ sqDist p (polarPoint 1 θ) := by
    have product := mul_nonneg (sub_nonneg.mpr order)
      (show 0 ≤ t+u-2*(X.1+Real.cos θ) by linarith only [Real.cos_le_one θ, xu, outside, order])
    dsimp [q, p, vsub, sqDist, polarPoint]
    nlinarith only [product]
  have bound (θ : ℝ) (left : -(Real.pi/2) ≤ θ-axisPhase p)
      (right : θ-axisPhase p ≤ Real.pi/2) (edge : Real.cos (θ-axisPhase p) = length p/2) :
      |θ-axisPhase q| ≤ d := by
    have inside := inward θ
    rw [disk_equation hq θ, disk_equation hp θ, edge] at inside
    have cosBound : length q/2 ≤ Real.cos (θ-axisPhase q) := by
      by_contra! bad
      nlinarith only [inside, mul_pos lq (sub_pos.mpr bad)]
    have ab : |θ-axisPhase q| ≤ Real.pi := abs_le.mpr
      ⟨by linarith only [gapL,left],by linarith only [gapR,right]⟩
    have cc : Real.cos |θ-axisPhase q| = Real.cos (θ-axisPhase q) := Real.cos_abs _
    have anti := Real.arccos_le_arccos cosBound
    rw [←cc, Real.arccos_cos (abs_nonneg _) ab] at anti
    exact anti
  have top := abs_le.mp (bound (axisPhase p+a) (by linarith [Real.pi_pos]) (by linarith)
    (by rwa [show axisPhase p+a-axisPhase p=a by ring]))
  have bottom := abs_le.mp (bound (axisPhase p-a) (by linarith) (by linarith [Real.pi_pos])
    (by rwa [show axisPhase p-a-axisPhase p= -a by ring,Real.cos_neg]))
  have mono := primitive_monotone hc hE hX density
  have hi := mono (show axisPhase p+a ≤ axisPhase q+d by linarith only [top.2])
  have lo := mono (show axisPhase q-d ≤ axisPhase p-a by linarith only [bottom.1])
  have fm := capMass_eq_halfMass (b:=b) (c:=c) (S:=(t,0)) (X:=X) lp (axisPhase_rep hp) near
  have gm := capMass_eq_halfMass (b:=b) (c:=c) (S:=(u,0)) (X:=X) lq (axisPhase_rep hq) qnear
  rw [axis_length (ut.le.trans order)] at fm
  rw [axis_length ut.le] at gm
  refine ⟨?_, lq, qnear⟩
  rw [fm, gm]
  change (primitive b c X (axisPhase p+a)-primitive b c X (axisPhase p-a))/2 ≤
    (primitive b c X (axisPhase q+d)-primitive b c X (axisPhase q-d))/2
  linarith only [hi,lo]

/-- A cosine-law triangle places any feasible squared eccentricity on the same shell axis. -/
private theorem realize {t s y : ℝ} (ht : 0 < t) (hs : 0 < s)
    (low : (t-s)^2 ≤ y) (high : y ≤ (t+s)^2) :
    ∃ X : Point, sqNorm X = y ∧ length (vsub (t,0) X) = s := by
  let x := (t^2+y-s^2)/(2*t)
  have xeq : (2*t)*x = t^2+y-s^2 := by
    dsimp [x]
    field_simp [ht.ne']
  have identity : (2*t)^2*(y-x^2) = ((t+s)^2-y)*(y-(t-s)^2) := by
    dsimp [x]
    field_simp [ht.ne']
    ring
  have nn : 0 ≤ y-x^2 := by
    by_contra! neg
    have negprod := mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0<2*t by linarith)) neg
    nlinarith only [identity, negprod, mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr low)]
  let X : Point := (x,Real.sqrt (y-x^2))
  have yx : sqNorm X = y := by
    dsimp [X,sqNorm]
    rw [Real.sq_sqrt nn]
    ring
  have ds : sqNorm (vsub (t,0) X) = s^2 := by
    simp only [X,vsub,sqNorm,zero_sub,neg_sq,Real.sq_sqrt nn]
    nlinarith only [xeq]
  refine ⟨X,yx,?_⟩
  have absEq := length_sq (vsub (t,0) X)
  rw [ds] at absEq
  have nonneg := length_nonneg (vsub (t,0) X)
  by_contra ne
  have den : 0 < length (vsub (t,0) X)+s := add_pos_of_nonneg_of_pos nonneg hs
  have zero : (length (vsub (t,0) X)-s)*(length (vsub (t,0) X)+s) = 0 := by
    nlinarith only [absEq]
  exact ne (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right den.ne'))

/-- A single accepted fixed-grid pair controls *all* larger actual shell radii.
The same X is held fixed during each angular-arc comparison. -/
theorem supported {b c E u limit : ℚ} {p : DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.Pair}
    (ok : DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.check b c E u limit p = true)
    (hc : 0 < c) (hE : 0 ≤ E) (outside : 1+E < u)
    (density : 0 ≤ densityMinimum b c E)
    {t s : ℝ} (order : (u : ℝ) ≤ t) (hs : 0 < s) (near : s ≤ 2)
    (eccentricity : (t-s)^2 ≤ (E : ℝ)^2) :
    max (capMass b c t s ((t-s)^2)) (capMass b c t s ((E : ℝ)^2)) ≤ (limit : ℝ) := by
  have hE' : 0 ≤ (E : ℝ) := by exact_mod_cast hE
  have outside' : 1+(E : ℝ) < (u : ℝ) := by exact_mod_cast outside
  have hu : 0 < (u : ℝ) := by linarith
  have ht := hu.trans_le order
  have one (y : ℝ) (lo : (t-s)^2 ≤ y) (hi : y ≤ (E : ℝ)^2) :
      capMass b c t s y ≤ (limit : ℝ) := by
    have roof : (E : ℝ)^2 ≤ (t+s)^2 :=
      pow_le_pow_left₀ hE' (by linarith only [outside',order,hs]) 2
    obtain ⟨X,hX,lX⟩ := realize ht hs lo (hi.trans roof)
    have normX : sqNorm X ≤ (E : ℝ)^2 := hX.trans_le hi
    obtain ⟨moves, positive, close⟩ := move_in (by exact_mod_cast hc) hE' normX density outside' order
      (lX.trans_le near)
    let S : Point := ((u : ℝ),0)
    let s₀ := length (vsub S X)
    have lS : length S = (u : ℝ) := axis_length hu.le
    have hL : length X ≤ (E : ℝ) := by
      by_contra! bad
      have prod := mul_pos (sub_pos.mpr bad)
        (show 0 < length X+(E : ℝ) by linarith only [hE',bad])
      nlinarith only [length_sq X, normX, prod]
    have left := length_vsub_triangle S X (0,0)
    rw [norm_to_origin, norm_to_origin, lS] at left
    have right := length_vsub_triangle S (0,0) X
    rw [norm_to_origin, length_vsub_swap (0,0) X, norm_to_origin, lS] at right
    change (u : ℝ) ≤ s₀ + length X at left
    change s₀ ≤ (u : ℝ) + length X at right
    have sLow : (u : ℝ)-(E : ℝ) ≤ s₀ := by linarith only [left,hL]
    have sHigh : s₀ ≤ (u : ℝ)+(E : ℝ) := by linarith only [right,hL]
    have range : Exact.Interval.Contains (DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.radialBox E u) s₀ := by
      constructor
      · change ((u-E : ℚ) : ℝ) ≤ s₀
        simpa only [Rat.cast_sub] using sLow
      · change s₀ ≤ ((min 2 (u+E) : ℚ) : ℝ)
        simpa only [Rat.cast_min, Rat.cast_ofNat, Rat.cast_add] using (le_min close sHigh)
    have minY : ((u : ℝ)-s₀)^2 ≤ sqNorm X := by
      have lower : 0 ≤ length X-((u : ℝ)-s₀) := by linarith only [left]
      have upper : 0 ≤ length X+((u : ℝ)-s₀) := by linarith only [right]
      nlinarith only [length_sq X, mul_nonneg lower upper]
    have charged := DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.eccentricity_sound ok hc.le positive range ⟨minY,normX⟩
    rw [lX, hX] at moves
    exact moves.trans (by simpa only [hX] using charged)
  exact max_le (one _ le_rfl eccentricity) (one _ eccentricity le_rfl)

end
end DiskCovering.N30.Lower.Classification.UnifiedKernels.GridTransfer
