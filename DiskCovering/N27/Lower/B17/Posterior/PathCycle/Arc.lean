module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank
public import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch
meta import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.N27.Root (upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual Residual.PhaseClosure.SourceGraphTransport Residual.SourcePathDomain
open Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance Residual.PhaseClosure.B17PrefixTransport
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Interval DiskCovering.Exact.Certificate Residual.RadianPathsPhaseBatch

noncomputable def xx (a b : Point) : ℝ := length (vsub a b)

theorem triangle (p q r : Point) : xx p r ≤ xx p q+xx q r := by
  let u := vsub p q
  let v := vsub q r
  have e : (xx p r)^2=(xx p q)^2+(xx q r)^2+2*dot u v := by
    simp only [xx,length_sq]
    dsimp [u,v,sqNorm,dot,vsub]
    ring
  have h := dot_le_length_mul u v
  have hn : 0≤xx p r := length_nonneg _
  have hz : 0≤xx p q+xx q r := add_nonneg (length_nonneg _) (length_nonneg _)
  have hsq : (xx p r)^2 ≤ (xx p q+xx q r)^2 := by
    change dot u v ≤ xx p q*xx q r at h
    nlinarith
  exact (sq_le_sq₀ hn hz).mp hsq

theorem xx_symm (p q : Point) : xx p q = xx q p := by
  unfold xx length
  congr 1
  dsimp [sqNorm,vsub]
  ring

theorem xx_bound {p q : Point} {a : ℝ} (ha : 0≤a) (h : sqDist p q≤a^2) : xx p q≤a :=
  length_le_of_sq_le ha h

private theorem unitPoint_wrap {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) :
    unitPoint (2*Real.pi*(turn b+(wrap a b : ℝ)))=unitPoint (2*Real.pi*turn b) := by
  by_cases h : b.val < a.val
  · simp only [wrap, ite_eq_left h, Rat.cast_one]
    rw [show 2*Real.pi*(turn b+1)=2*Real.pi*turn b+2*Real.pi by ring]
    exact unitPoint_add_two_pi _
  · simp [wrap, h]

private noncomputable def middle (a b : Point) : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
private theorem middle_distances (a b : Point) :
    sqDist (middle a b) a=sqDist a b/4 ∧ sqDist (middle a b) b=sqDist a b/4 := by
  constructor <;> unfold middle sqDist <;> ring

theorem span_of_chord (left right : Fin 17) (ell : Fin 4)
    (hbranch : (Residual.SourcePathDomain.Cyclic.steps left right : ℚ)*radianGapCap < circumferenceLower-radianPathCap ell)
    (turn : Fin 17 → ℝ) (hturn : Residual.SourcePathDomain.Cyclic.Domain turn)
    (hchord : xx (unitPoint (2*Real.pi*turn left)) (unitPoint (2*Real.pi*turn right)) ≤
      2*(((ell.val+1 : ℕ) : ℝ)*upperRadius)) :
    2*Real.pi*forwardSpan turn left right ≤ (radianPathCap ell : ℝ) := by
  have cyclicCheck : Residual.SourcePathDomain.Cyclic.check 17=true := by native_decide
  let a : ℝ := ((ell.val+1 : ℕ) : ℝ)*upperRadius
  have ha0 : 0 < a := by
    dsimp only [a]
    exact mul_pos (by positivity) upperRadius_pos
  have ha1 : a < 1 := by
    have h := (scalar_check.1 ell).2.1
    dsimp only [a,upperRadius]
    exact_mod_cast h
  have hasin := arcsin_original_cap ell
  change 2*Real.arcsin a ≤ (radianPathCap ell : ℝ) at hasin
  have hlen : length (vsub (unitPoint (2*Real.pi*turn left)) (unitPoint (2*Real.pi*turn right))) ≤ 2*a := hchord
  have hsq := length_sq (vsub (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*turn right)))
  change _=sqDist _ _ at hsq
  have hlen0 := length_nonneg (vsub (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*turn right)))
  have hdist : sqDist (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))) ≤ (2*a)^2 := by
    rw [unitPoint_wrap]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hlen)) (show 0 ≤ 2*a+length
      (vsub (unitPoint (2*Real.pi*turn left)) (unitPoint (2*Real.pi*turn right))) by linarith)]
  have hg := Residual.SourcePathDomain.Cyclic.span_bounds cyclicCheck turn hturn left right
  have hradcap : 2*Real.pi*(Residual.PathDomain.gapCap : ℝ) ≤ (radianGapCap : ℝ) := by
    have hq : (2 : ℝ)*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ)*(Residual.PathDomain.gapCap : ℝ) ≤ radianGapCap := by
      exact_mod_cast scalar_check.2.1
    have hn : (0 : ℝ) ≤ Residual.PathDomain.gapCap := by norm_num [Residual.PathDomain.gapCap,Residual.PathDomain.scale]
    have hpi := mul_le_mul_of_nonneg_right DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2 hn
    linarith
  have hspan : 2*Real.pi*forwardSpan turn left right ≤
      (Residual.SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ) := by
    have hfirst := mul_le_mul_of_nonneg_left hg.2 (show (0 : ℝ) ≤ 2*Real.pi by positivity)
    have hsecond := mul_le_mul_of_nonneg_left hradcap (Nat.cast_nonneg (Residual.SourcePathDomain.Cyclic.steps left right))
    nlinarith
  have hcirc : (circumferenceLower : ℝ) ≤ 2*Real.pi := by
    have h : (circumferenceLower : ℝ) ≤ 2*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo : ℝ) := by
      exact_mod_cast scalar_check.2.2.1
    linarith [DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1]
  have hbranchR : (Residual.SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ) <
      (circumferenceLower : ℝ)-(radianPathCap ell : ℝ) := by
    exact_mod_cast hbranch
  have hlift : 2*Real.pi*(turn right+(wrap left right : ℝ))-
      2*Real.pi*turn left=2*Real.pi*forwardSpan turn left right := by
    unfold forwardSpan
    ring
  have hm := middle_distances (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ))))
  have hlo : sqDist (middle (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))))
      (unitPoint (2*Real.pi*turn left)) ≤ 4*(a/2)^2 := by rw [hm.1]; nlinarith
  have hhi : sqDist (middle (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))) ≤ 4*(a/2)^2 := by
    rw [hm.2]
    nlinarith
  have hshort : 2*Real.pi*(turn right+(wrap left right : ℝ))-
      2*Real.pi*turn left < 2*Real.pi-2*Real.arcsin (2*(a/2)) := by
    rw [hlift,show 2*(a/2)=a by ring]
    linarith
  have hord : 2*Real.pi*turn left ≤
      2*Real.pi*(turn right+(wrap left right : ℝ)) := by
    apply sub_nonneg.mp
    rw [hlift]
    exact mul_nonneg (by positivity) hg.1
  have h := DiskCovering.Geometry.Radial.BoundaryArcCapacity.span_le_cap_of_lt_complement
    (show 0 ≤ a/2 by linarith) (show a/2 < 1/2 by linarith) hord hshort hlo hhi
  rw [hlift,show 2*(a/2)=a by ring] at h
  exact h.trans hasin

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
