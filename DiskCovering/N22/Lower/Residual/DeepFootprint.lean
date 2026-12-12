module

public import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
public import DiskCovering.N22.Lower.Geometry.CircleFootprintCaps

@[expose] public section

/-!
The two-circle cost of the one actual deep center.

The geometric footprint at the origin is treated separately.  Away from
the origin, a finite closed interval mesh bounds the two actual arccosines
using exact rational cosine bounds.  In particular the outer footprint is
not incorrectly assumed to decrease on [1/10,1].
-/

namespace DiskCovering.N22.Lower.Residual.DeepFootprint

open Compact.RectanglePrimitives DiskCovering.N22.Lower.Residual.BallEndpoint

noncomputable def paired (d : ℝ) : ℝ :=
  DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint (9/10) d+
    (11/10)*DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint (11/10) d

theorem footprint_agrees (q d : ℝ) :
    DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.footprint q d=DiskCovering.N22.Lower.Residual.RadialFootprint.footprint q d := by
  simp [DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.footprint,DiskCovering.N22.Lower.Residual.RadialFootprint.footprint,cosLaw]

theorem paired_eq {d : ℝ} (hd : d≠0) : paired d=DiskCovering.N22.Lower.Residual.RadialFootprint.paired d := by
  simp only [paired,DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint_eq hd,footprint_agrees,
    DiskCovering.N22.Lower.Residual.RadialFootprint.paired]

theorem paired_small {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1/10) : paired d ≤ 1 := by
  have hz := DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint_outer_zero hd0
    (by norm_num : (1 : ℝ) < 11/10) (by linarith : d+1 ≤ 11/10)
  have hi := (DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint_mem (9/10) d).2
  simp only [paired,hz,mul_zero,add_zero]
  exact hi

structure PairCap where
  inner : ℚ
  outer : ℚ
  deriving DecidableEq

def innerLower (lo : ℚ) : ℚ :=
  (lo^2+(9/10)^2-1)/(2*lo*(9/10))

def outerLower (lo hi : ℚ) : ℚ :=
  lo/(2*(11/10))+((11/10)^2-1)/(2*(11/10)*hi)

def acosCheck (lower upper : ℚ) : Bool :=
  decide (0 ≤ upper ∧ upper ≤ 1 ∧
    (upper=1 ∨ (cosine upper).hi ≤ lower))

theorem acosCheck_sound {lower upper : ℚ} (hc : acosCheck lower upper=true)
    {x : ℝ} (hx : (lower : ℝ) ≤ x) : Real.arccos x/Real.pi ≤ (upper : ℝ) := by
  unfold acosCheck at hc
  have hh : 0 ≤ upper ∧ upper ≤ 1 ∧
      (upper=1 ∨ (cosine upper).hi ≤ lower) := of_decide_eq_true hc
  rcases hh.2.2 with heq | hcos
  · subst upper
    norm_num only [Rat.cast_one]
    apply (div_le_iff₀ Real.pi_pos).2
    simpa using Real.arccos_le_pi x
  · apply acos_upper ⟨hh.1,hh.2.1⟩
    exact (show ((cosine upper).hi : ℝ) ≤ (lower : ℝ) by exact_mod_cast hcos).trans hx

/-- A safe lower cosine on a rectangle in the outer-circle radius.  The
positive reciprocal term uses the right endpoint and the linear term the
left endpoint; no derivative sign is postulated. -/
theorem cosLaw_lower_interval {q lo hi d : ℝ}
    (hq : 0 < q) (hq2 : 1 ≤ q^2) (hlo : 0 < lo)
    (hdlo : lo ≤ d) (hdhi : d ≤ hi) :
    lo/(2*q)+(q^2-1)/(2*q*hi) ≤ cosLaw d 1 q := by
  have hd : 0 < d := hlo.trans_le hdlo
  have hhi : 0 < hi := hd.trans_le hdhi
  have hlin := div_le_div_of_nonneg_right hdlo (show 0 ≤ 2*q by positivity)
  have hrec : (q^2-1)/(2*q*hi) ≤ (q^2-1)/(2*q*d) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*q*hi)
      (by positivity : 0 < 2*q*d)).2
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdhi (by positivity : 0 ≤ 2*q))
      (sub_nonneg.mpr hq2)
  have he : cosLaw d 1 q=d/(2*q)+(q^2-1)/(2*q*d) := by
    dsimp [cosLaw]
    field_simp [hq.ne',hd.ne']
    ring
  rw [he]
  exact add_le_add hlin hrec

def rowCheck (lo hi : ℚ) (c : PairCap) : Bool :=
  decide (0 < lo ∧ lo ≤ hi ∧
    acosCheck (innerLower lo) c.inner=true ∧
    acosCheck (outerLower lo hi) c.outer=true ∧
    c.inner+(11/10)*c.outer ≤ 101/100)

theorem rowCheck_sound (lo hi : ℚ) (c : PairCap)
    (hc : rowCheck lo hi c=true) {d : ℝ}
    (hdlo : (lo : ℝ) ≤ d) (hdhi : d ≤ (hi : ℝ)) : paired d ≤ (101/100 : ℝ) := by
  unfold rowCheck at hc
  have hh : 0 < lo ∧ lo ≤ hi ∧
      acosCheck (innerLower lo) c.inner=true ∧
      acosCheck (outerLower lo hi) c.outer=true ∧
      c.inner+(11/10)*c.outer ≤ 101/100 := of_decide_eq_true hc
  rcases hh with ⟨hloQ,_,hinner,houter,hprice⟩
  have hlo : (0 : ℝ) < lo := by exact_mod_cast hloQ
  have hd : 0 < d := hlo.trans_le hdlo
  have hinnerArg : (innerLower lo : ℝ) ≤ cosLaw d 1 (9/10) := by
    have h := cosLaw_mono_radius (b := (1 : ℝ)) hlo (by norm_num : (0 : ℝ) < 9/10) hdlo
      (by nlinarith [sq_nonneg (lo : ℝ)] : (9/10 : ℝ)^2 ≤ (lo : ℝ)^2+(1 : ℝ)^2)
    have he : (innerLower lo : ℝ)=cosLaw (lo : ℝ) 1 (9/10) := by
      norm_num [innerLower,cosLaw]
    rwa [← he] at h
  have houterArg : (outerLower lo hi : ℝ) ≤ cosLaw d 1 (11/10) := by
    have h := cosLaw_lower_interval (by norm_num : (0 : ℝ) < 11/10)
      (by norm_num : (1 : ℝ) ≤ (11/10)^2) hlo hdlo hdhi
    have he : (outerLower lo hi : ℝ)=
        (lo : ℝ)/(2*(11/10))+((11/10 : ℝ)^2-1)/(2*(11/10)*(hi : ℝ)) := by
      norm_num [outerLower]
    rwa [← he] at h
  have hiCap := acosCheck_sound hinner hinnerArg
  have hoCap := acosCheck_sound houter houterArg
  have hbudget : (c.inner : ℝ)+(11/10)*(c.outer : ℝ) ≤ 101/100 := by
    have hh := Rat.cast_le (K := ℝ).mpr hprice
    push_cast at hh
    exact hh
  rw [paired_eq hd.ne']
  change Real.arccos (cosLaw d 1 (9/10))/Real.pi+
    (11/10)*(Real.arccos (cosLaw d 1 (11/10))/Real.pi) ≤ 101/100
  linarith

structure Certificate (n : ℕ) where
  cut : Fin (n+1) → ℚ
  row : Fin n → PairCap

def check {n : ℕ} (c : Certificate n) : Bool :=
  decide (0 < n ∧ c.cut 0=1/10 ∧ c.cut (Fin.last n)=1 ∧
    ∀ i, rowCheck (c.cut i.castSucc) (c.cut i.succ) (c.row i)=true)

theorem check_sound {n : ℕ} (c : Certificate n) (hc : check c=true)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : paired d ≤ (101/100 : ℝ) := by
  by_cases hsmall : d ≤ 1/10
  · have h := paired_small hd.1 hsmall
    linarith
  unfold check at hc
  have hh : 0 < n ∧ c.cut 0=1/10 ∧ c.cut (Fin.last n)=1 ∧
      ∀ i, rowCheck (c.cut i.castSucc) (c.cut i.succ) (c.row i)=true :=
    of_decide_eq_true hc
  have hfirst : ((c.cut 0 : ℚ) : ℝ) ≤ d := by
    rw [hh.2.1]
    norm_num
    exact (lt_of_not_ge hsmall).le
  have hlast : d ≤ ((c.cut (Fin.last n) : ℚ) : ℝ) := by
    rw [hh.2.2.1]
    simpa using hd.2
  obtain ⟨i,hlo,hhi⟩ := finite_mesh_cover hh.1
    (fun j => (c.cut j : ℝ)) hfirst hlast
  exact rowCheck_sound _ _ _ (hh.2.2.2 i) hlo hhi

end DiskCovering.N22.Lower.Residual.DeepFootprint
