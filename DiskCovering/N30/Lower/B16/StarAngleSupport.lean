module

public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import Mathlib.Tactic
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

namespace DiskCovering.N30.Lower.B16.StarAngleSupport

noncomputable def faceSupport (x : ℝ) : ℝ := Real.sin x * (1 + Real.cos x)

def leaf (k cap a b : ℚ) : Prop :=
  let q := (a+b)/2
  let e := (b-a)/2
  |q| ≤ 7 ∧ |2*q| ≤ 7 ∧
    (Exact.Interval.RationalTrig.sinRadianBounds q).2 + (Exact.Interval.RationalTrig.sinRadianBounds (2*q)).2/2 +
      k*q + (2+max 1 |k|)*e ≤ cap

instance (k cap a b : ℚ) : Decidable (leaf k cap a b) := by unfold leaf; infer_instance

def check (k cap : ℚ) : Nat → ℚ → ℚ → Bool
  | 0, a, b => decide (leaf k cap a b)
  | n+1, a, b =>
    if leaf k cap a b then true else
      let q := (a+b)/2
      check k cap n a q && check k cap n q b

theorem leaf_sound {k cap a b : ℚ} {x : ℝ} (h : leaf k cap a b)
    (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) : faceSupport x + k*x ≤ cap := by
  let q : ℚ := (a+b)/2
  let e : ℚ := (b-a)/2
  change |q| ≤ 7 ∧ |2*q| ≤ 7 ∧ _ at h
  obtain ⟨hq,hqq,hu⟩ := h
  have h1 := (Exact.Interval.RationalTrig.sinRadian_enclosed q hq).2
  have h2 := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*q) hqq).2
  have ha : (q : ℝ) - e = a := by dsimp [q,e]; push_cast; ring
  have hb : (q : ℝ) + e = b := by dsimp [q,e]; push_cast; ring
  have he : |x-(q : ℝ)| ≤ (e : ℝ) := abs_le.mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have he2 : |2*x-((2*q : ℚ) : ℝ)| ≤ 2*(e : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_ofNat, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hs := (abs_le.mp ((Real.abs_sin_sub_sin_le x (q : ℝ)).trans he)).2
  have ht := (abs_le.mp ((Real.abs_sin_sub_sin_le (2*x) ((2*q : ℚ) : ℝ)).trans he2)).2
  have hlin : (k : ℝ)*(x-q) ≤ (max 1 |(k : ℝ)|) * (e : ℝ) := calc
    _ ≤ |(k : ℝ)*(x-q)| := le_abs_self _
    _ = |(k : ℝ)| * |x-q| := abs_mul _ _
    _ ≤ (max 1 |(k : ℝ)|) * (e : ℝ) := mul_le_mul (le_max_right _ _) he
      (abs_nonneg _) ((abs_nonneg _).trans (le_max_right _ _))
  have hcap : ((Exact.Interval.RationalTrig.sinRadianBounds q).2 : ℝ) +
      ((Exact.Interval.RationalTrig.sinRadianBounds (2*q)).2 : ℝ)/2 + (k : ℝ)*q + (2 + max 1 |(k : ℝ)|) * (e : ℝ) ≤ cap := by
    exact_mod_cast hu
  rw [Real.sin_two_mul] at ht
  unfold faceSupport
  linarith only [h1,h2,hs,ht,hlin,hcap]

theorem check_sound {k cap : ℚ} (n : Nat) {a b : ℚ} {x : ℝ}
    (h : check k cap n a b = true) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) :
    faceSupport x + k*x ≤ cap := by
  induction n generalizing a b with
  | zero => exact leaf_sound (of_decide_eq_true h) hx
  | succ n ih =>
    by_cases hl : leaf k cap a b
    · exact leaf_sound hl hx
    · simp only [check, ite_eq_right hl, Bool.and_eq_true] at h
      rcases le_total x (((a+b)/2 : ℚ) : ℝ) with hp | hp
      · exact ih h.1 ⟨hx.1,hp⟩
      · exact ih h.2 ⟨hp,hx.2⟩

private theorem domain {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    ((0:ℚ):ℝ) ≤ x ∧ x ≤ ((13/4:ℚ):ℝ) := by
  norm_num
  exact ⟨hx.1, by linarith [hx.2,Real.pi_lt_d2]⟩

/- All three finite split searches cover their entire closed angle interval. -/
set_option maxRecDepth 2000 in
theorem single {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    faceSupport x + x/2 ≤ 93667/50000 := by
  have h := check_sound (k:=1/2) (cap:=93667/50000) 18 (x:=x)
    (a:=0) (b:=13/4) (by native_decide) (domain hx)
  norm_num at h ⊢
  linarith

theorem positive {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    faceSupport x + 5*x/8 ≤ 51/25 := by
  have h := check_sound (k:=5/8) (cap:=51/25) 15 (x:=x)
    (a:=0) (b:=13/4) (by native_decide) (domain hx)
  norm_num at h ⊢
  linarith

theorem negative {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    faceSupport x - 5*x/8 ≤ 18/25 := by
  have h := check_sound (k:=-(5/8)) (cap:=18/25) 15 (x:=x)
    (a:=0) (b:=13/4) (by native_decide) (domain hx)
  norm_num at h ⊢
  linarith

end DiskCovering.N30.Lower.B16.StarAngleSupport
