module

public import DiskCovering.N29.Lower.Classification.OverlapPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.Overlap
noncomputable section

def upperAtan (x : ℝ) := x-x^3/3+x^5/5

theorem atan_le_upper {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ upperAtan x := by
  have deriv (t : ℝ) : HasDerivAt (fun y => upperAtan y - Real.arctan y)
      (t^6/(1+t^2)) t := by
    have cubic := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)
    have quintic := cubic.add (((hasDerivAt_id t).pow 5).div_const 5)
    have hd := quintic.sub (Real.hasDerivAt_arctan t)
    convert hd using 1 <;> first | rfl | (dsimp; field_simp [show 1+t^2 ≠ 0 by positivity]; ring)
  have inc := monotone_of_hasDerivAt_nonneg deriv (fun t => by positivity)
  have h := inc hx
  exact sub_nonneg.mp (show 0 ≤ upperAtan x - Real.arctan x by simpa [upperAtan] using h)

def phi (q p t : ℝ) :=
  q*(2*t)/(1+t^2)-p*Real.arctan (2*t/(q-1+(q+1)*t^2))

theorem lower_phi {q p c t : ℝ} (hq : 1 < q) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hpoly : 0 ≤ numerator q p c t) : -c ≤ phi q p t := by
  let d := q-1+(q+1)*t^2
  have hd : 0 < d := by dsimp [d]; positivity
  have h1 : 0 < 1+t^2 := by positivity
  have hmul : 0 < 15*d^5*(1+t^2) := by positivity
  have identity : numerator q p c t =
      (c+q*(2*t)/(1+t^2)-p*upperAtan (2*t/d))*(15*d^5*(1+t^2)) := by
    unfold numerator upperAtan
    change 15*d^5*(c*(1+t^2)+q*(2*t))-p*(1+t^2)*_ = _
    field_simp [hd.ne',h1.ne',d]; ring
  rw [identity] at hpoly
  have hRat := nonneg_of_mul_nonneg_left hpoly hmul
  have hAt := mul_le_mul_of_nonneg_left (atan_le_upper (show 0 ≤ 2*t/d by positivity)) hp
  change -c ≤ q*(2*t)/(1+t^2)-p*Real.arctan (2*t/d)
  linarith

theorem lower_451 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : -(43/50) ≤ phi (451/100) 22 t :=
  lower_phi (by norm_num) (by norm_num) h0 (price0_nonneg t h0 h1)

theorem lower_49 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : -(14/25) ≤ phi (49/10) 24 t :=
  lower_phi (by norm_num) (by norm_num) h0 (price1_nonneg t h0 h1)

/-- Coordinates of either extreme of the normalized physical footprint,
expressed in terms of the center's scaled distance and the target radius. -/
structure Foot (q D : ℝ) where
  c : ℝ
  s : ℝ
  c0 : 0 ≤ c
  s0 : 0 ≤ s
  unit : c^2+s^2=1
  metric : D^2=(q-c)^2+s^2

def Foot.beta {q D : ℝ} (F : Foot q D) := Real.arctan (F.s/(q-F.c))

theorem Foot.param {q D : ℝ} (F : Foot q D) (hq : 1 < q) :
    let t := F.s/(1+F.c)
    0 ≤ t ∧ t ≤ 1 ∧ ∀ p, phi q p t = q*F.s-p*F.beta := by
  have h1 : 0 < 1+F.c := by linarith [F.c0]
  have hc : F.c ≤ 1 := by nlinarith [F.unit,sq_nonneg F.s,F.c0]
  have hs : F.s ≤ 1 := by nlinarith [F.unit,sq_nonneg F.c,F.s0]
  let t := F.s/(1+F.c)
  have ht : 0 ≤ t := div_nonneg F.s0 h1.le
  have hden : 0 < q-1+(q+1)*t^2 := by positivity
  have ha : 2*t/(1+t^2) = F.s := by
    apply (div_eq_iff (show 1+t^2 ≠ 0 by positivity)).mpr
    dsimp [t]; field_simp [h1.ne']; nlinarith [congrArg (fun z : ℝ => z*F.s) F.unit]
  have hb : 2*t/(q-1+(q+1)*t^2) = F.s/(q-F.c) := by
    apply (div_eq_div_iff hden.ne' (show q-F.c ≠ 0 by linarith)).mpr
    dsimp [t]; field_simp [h1.ne'];
      nlinarith [congrArg (fun z : ℝ => z*F.s*(q+1)) F.unit]
  refine ⟨ht,(div_le_iff₀ h1).mpr (by linarith [F.c0]),fun p => ?_⟩
  change q*(2*t)/(1+t^2)-p*Real.arctan _ = _
  rw [mul_div_assoc,ha,hb]
  rfl

theorem Foot.trig {q D : ℝ} (F : Foot q D) (hq : 1 < q) (hD : 0 < D) :
    D*Real.cos F.beta = q-F.c ∧ D*Real.sin F.beta = F.s := by
  have hc : F.c ≤ 1 := by nlinarith [F.unit,sq_nonneg F.s,F.c0]
  have hpos : 0 < q-F.c := by linarith
  have hh : Real.sqrt (1+(F.s/(q-F.c))^2) = D/(q-F.c) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp [hpos.ne']; nlinarith [F.metric]
  rw [Foot.beta,Real.cos_arctan,Real.sin_arctan,hh]
  constructor <;> field_simp [hpos.ne',hD.ne']

theorem decreasing_charge {p k : ℝ} (hk : 0 ≤ k) (hp : k ≤ p) :
    Antitone (fun a : ℝ => k*Real.sin a-p*a) := by
  have hm : Monotone (fun a : ℝ => p*a-k*Real.sin a) :=
    monotone_of_hasDerivAt_nonneg (fun a => by
      have h : HasDerivAt (fun t : ℝ => p*t) p a := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id a).const_mul p
      exact h.sub ((Real.hasDerivAt_sin a).const_mul k))
      (fun a => by dsimp; linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one a) hk])
  intro a b hab
  have := hm hab
  dsimp at this ⊢
  linarith

/-- The lower price holds also for a backwards center-axis step Δ. The same
physical handover gives the upper bound on Δ used by this theorem. -/
theorem edge_charge {q p a b c Δ : ℝ} (F : Foot q a) (G : Foot q b)
    (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) (hp : a*b ≤ p)
    (hang : Δ ≤ F.beta+G.beta)
    (price : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → -c ≤ phi q p t) :
    -c-1/2 ≤ (a*b*Real.sin Δ-p*Δ)/2 := by
  obtain ⟨ha1,ha2,hay⟩ := F.param hq
  obtain ⟨hb1,hb2,hby⟩ := G.param hq
  have hpa := price _ ha1 ha2
  have hpb := price _ hb1 hb2
  rw [hay] at hpa
  rw [hby] at hpb
  obtain ⟨hca,hsa⟩ := F.trig hq ha
  obtain ⟨hcb,hsb⟩ := G.trig hq hb
  have hprod : a*b*Real.sin (F.beta+G.beta) =
      F.s*(q-G.c)+(q-F.c)*G.s := by
    rw [Real.sin_add,← hsa,← hcb,← hca,← hsb]; ring
  have hcross : F.s*G.c+F.c*G.s ≤ 1 := by
    nlinarith [F.unit,G.unit,sq_nonneg (F.s-G.c),sq_nonneg (F.c-G.s)]
  have hcomp := decreasing_charge (mul_pos ha hb).le hp hang
  dsimp at hcomp
  rw [hprod] at hcomp
  linarith

end
end DiskCovering.N29.Lower.Classification.Overlap
