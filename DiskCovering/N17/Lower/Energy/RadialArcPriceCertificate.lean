module

public import DiskCovering.Energy.Graph.RadialArcPrice
public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.N17.Lower.Geometry.WeightedAnchorAngle

@[expose] public section

/-! A checked three-point bracket for the price of a pair of angular caps.
Every proposal is rational. Soundness retains the full weighted hypothesis. -/

namespace DiskCovering.N17.Lower.Energy.RadialArcPrice
open DiskCovering.Energy.Graph.RadialArcPrice (Branch cap capCos capCos_range capacity capacity_antitone score score_le_bracket)

open Exact.Interval Set

/-- The norm bound coming from arbitrary convex combinations of the two
unit anchors. The near and far distance caps are independent parameters. -/
noncomputable def Weighted (u v h R : ℝ) : Prop :=
  ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    1 + R^2 - 2 * Real.sqrt (w^2+(1-w)^2+2*w*(1-w)*Real.cos (2*Real.pi*h)) * R ≤
      w*u^2 + (1-w)*v^2

theorem near_radius {u v h R : ℝ} (hu : 0 ≤ u) (hW : Weighted u v h R) : 1-u ≤ R := by
  have h := hW 1 zero_le_one le_rfl
  norm_num at h
  by_contra! hn
  have hp := mul_pos (show 0 < 1-R-u by linarith) (show 0 < 1-R+u by linarith)
  nlinarith

theorem cap_pair_of_weighted {u v cut h R : ℝ} (b : Branch u v cut)
    (hR : R ∈ Icc (1-u) cut) (hh : h < 1/4) (hW : Weighted u v h R) :
    h ≤ (cap u R + cap v R)/2 := by
  have hR0 : 0 < R := by linarith [hR.1, b.near_lt]
  have hu := capCos_range b.near_pos.le (by linarith [b.near_lt])
    ⟨hR.1, hR.2.trans b.cut_le_one⟩
  have hv := capCos_range (b.near_pos.le.trans b.near_le_far) b.far_lt
    ⟨by linarith [hR.1, b.near_le_far], hR.2.trans b.cut_le_one⟩
  have hθ : 2*Real.pi*h < Real.pi/2 := by nlinarith [Real.pi_pos]
  have H := Geometry.WeightedAnchorAngle.le_add hθ
    (Real.arccos_nonneg (capCos u R)) (Real.arccos_nonneg (capCos v R)) ?_
  · unfold cap
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    rw [← add_div]
    apply (le_div_iff₀ Real.pi_pos).2
    linarith
  · intro w hw₀ hw₁
    rw [Real.cos_arccos (by linarith [hu.1]) hu.2,
      Real.cos_arccos (by linarith [hv.1]) hv.2]
    have hw := hW w hw₀ hw₁
    have he (d : ℝ) : capCos d R * (2*R) = 1+R^2-d^2 := by
      unfold capCos
      field_simp
    apply le_of_mul_le_mul_right ?_ (show 0 < 2*R by positivity)
    rw [add_mul, mul_assoc, he, mul_assoc, he]
    linear_combination hw

/-- A normalized arccosine interval, checked by monotonicity of cosine. -/
def angleCheck (x : ℚ) (a : Bounds) : Bool := decide
  (0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ 1/2 ∧
    (Exact.Interval.RationalTrig.cosTurnBounds (a.hi/2)).2 ≤ x ∧ x ≤ (Exact.Interval.RationalTrig.cosTurnBounds (a.lo/2)).1)

theorem angleCheck_sound {x : ℚ} {a : Bounds} (h : angleCheck x a = true) :
    Contains a (Real.arccos (x:ℝ) / Real.pi) := by
  obtain ⟨hl, hlh, hh, hc1, hc2⟩ := of_decide_eq_true h
  have hl' : (0:ℝ) ≤ a.lo := by exact_mod_cast hl
  have hh' : (a.hi:ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hh
    norm_num at h ⊢
    exact h
  have hlh' : (a.lo:ℝ) ≤ a.hi := by exact_mod_cast hlh
  have hcl := (Exact.Interval.RationalTrig.cosTurn_enclosed (a.lo/2) (by constructor <;> linarith)).1
  have hch := (Exact.Interval.RationalTrig.cosTurn_enclosed (a.hi/2) (by constructor <;> linarith)).2
  have hcl' : (x:ℝ) ≤ Real.cos (Real.pi*(a.lo:ℝ)) := by
    have hc : (x:ℝ) ≤ ((Exact.Interval.RationalTrig.cosTurnBounds (a.lo/2)).1:ℝ) := by exact_mod_cast hc2
    have he : 2*Real.pi*((a.lo/2:ℚ):ℝ) = Real.pi*(a.lo:ℝ) := by push_cast; ring
    rw [he] at hcl
    exact hc.trans hcl
  have hch' : Real.cos (Real.pi*(a.hi:ℝ)) ≤ (x:ℝ) := by
    have hc : ((Exact.Interval.RationalTrig.cosTurnBounds (a.hi/2)).2:ℝ) ≤ (x:ℝ) := by exact_mod_cast hc1
    have he : 2*Real.pi*((a.hi/2:ℚ):ℝ) = Real.pi*(a.hi:ℝ) := by push_cast; ring
    rw [he] at hch
    exact hch.trans hc
  have h₁ := Real.arccos_le_arccos hcl'
  have h₂ := Real.arccos_le_arccos hch'
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hl') (by nlinarith [Real.pi_pos])] at h₁
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le (hl'.trans hlh')) (by nlinarith [Real.pi_pos])] at h₂
  exact ⟨(le_div_iff₀ Real.pi_pos).2 (by linarith),
    (div_le_iff₀ Real.pi_pos).2 (by linarith)⟩

structure Sample where
  radius : ℚ
  nearAngle : Bounds
  farAngle : Bounds
  complement : Bounds
  deriving DecidableEq, Repr

def ratCos (d R : ℚ) : ℚ := (1+R^2-d^2)/(2*R)

def Sample.check (s : Sample) (u v : ℚ) : Bool :=
  angleCheck (ratCos u s.radius) s.nearAngle &&
  angleCheck (ratCos v s.radius) s.farAngle &&
  angleCheck (u/(s.radius-u)) s.complement

def Sample.lower (s : Sample) (p : ℚ) : ℚ :=
  1/2-s.complement.hi+p*(s.nearAngle.lo+s.farAngle.lo)/2

def Sample.upper (s : Sample) (p : ℚ) : ℚ :=
  1/2-s.complement.lo+p*(s.nearAngle.hi+s.farAngle.hi)/2

private theorem capacity_eq_complement (u R : ℝ) :
    capacity u R = 1/2-Real.arccos (u/(R-u))/Real.pi := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  unfold capacity
  field_simp [Real.pi_pos.ne']
  ring

private theorem Sample.sound {s : Sample} {u v p : ℚ} (hp : 0 ≤ p)
    (h : s.check u v = true) :
    Contains s.nearAngle (cap u s.radius) ∧
      Contains s.farAngle (cap v s.radius) ∧
      Contains s.complement (Real.arccos ((u:ℝ)/((s.radius:ℝ)-u))/Real.pi) ∧
      (s.lower p:ℝ) ≤ score u v p s.radius ∧ score u v p s.radius ≤ (s.upper p:ℝ) := by
  simp only [Sample.check, Bool.and_eq_true] at h
  have hn := angleCheck_sound h.1.1
  have hf := angleCheck_sound h.1.2
  have hc := angleCheck_sound h.2
  push_cast [ratCos] at hn hf hc
  change Contains s.nearAngle (cap u s.radius) at hn
  change Contains s.farAngle (cap v s.radius) at hf
  have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
  have hm := mul_le_mul_of_nonneg_left (add_le_add hn.1 hf.1) hp'
  have hM := mul_le_mul_of_nonneg_left (add_le_add hn.2 hf.2) hp'
  refine ⟨hn, hf, hc, ?_, ?_⟩ <;>
    simp only [score, Sample.lower, Sample.upper, capacity_eq_complement, Rat.cast_add,
      Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat] <;>
    linarith [hc.1, hc.2]

structure Certificate where
  left : Sample
  middle : Sample
  right : Sample
  cutoffComplement : Bounds
  deriving DecidableEq, Repr

def facts (c : Certificate) (u v cut hcap p limit : ℚ) : Prop :=
  0 < u ∧ u < 1/3 ∧ u ≤ v ∧ v < 1 ∧ 1-u ≤ cut ∧
  cut^2 < 1-u^2 ∧ 1-v^2 ≤ (1-u)^2 ∧ hcap < 1/4 ∧ 0 ≤ p ∧
  1-u ≤ c.left.radius ∧ c.left.radius < c.middle.radius ∧
  c.middle.radius < c.right.radius ∧ c.right.radius ≤ cut ∧
  c.left.upper p ≤ c.middle.lower p ∧ c.right.upper p ≤ c.middle.lower p ∧
  1/2-c.left.complement.lo+p*(c.right.nearAngle.hi+c.left.farAngle.hi)/2 ≤ limit ∧
  1/2-c.cutoffComplement.lo+p*hcap ≤ limit

instance (c : Certificate) (u v cut hcap p limit : ℚ) :
    Decidable (facts c u v cut hcap p limit) := by unfold facts; infer_instance

def check (c : Certificate) (u v cut hcap p limit : ℚ) : Bool :=
  decide (facts c u v cut hcap p limit) &&
  c.left.check u v && c.middle.check u v && c.right.check u v &&
    angleCheck (u/(cut-u)) c.cutoffComplement

theorem sound {c : Certificate} {u v cut hcap p limit : ℚ}
    (hc : check c u v cut hcap p limit = true) {h R : ℝ} (hh : h ≤ hcap)
    (hw : Weighted u v h R) :
    capacity u R+(p:ℝ)*h ≤ (limit:ℝ) := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hf, hl⟩, hm⟩, hr⟩, hcut⟩ := hc
  obtain ⟨hu, hu', huv, hv, hcg, hcs, hfs, hhc, hp, hlg, hlm, hmr, hrc,
    hL, hR, hbudget, hhigh⟩ := of_decide_eq_true hf
  have hu'' : (u:ℝ) < 1/3 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hu'
    push_cast at h
    exact h
  have hhc' : (hcap:ℝ) < 1/4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hhc
    push_cast at h
    exact h
  have b : Branch (u:ℝ) v cut := ⟨by exact_mod_cast hu, hu'',
    by exact_mod_cast huv, by exact_mod_cast hv, by exact_mod_cast hcg,
    by exact_mod_cast hcs, by exact_mod_cast hfs⟩
  have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
  have hRlo := near_radius b.near_pos.le hw
  by_cases hRc : R ≤ (cut:ℝ)
  · have hcap := cap_pair_of_weighted b ⟨hRlo, hRc⟩
      (hh.trans_lt hhc') hw
    obtain ⟨_, hfl, hcl, _, hsl⟩ := Sample.sound hp hl
    obtain ⟨_, _, _, hsm, _⟩ := Sample.sound hp hm
    obtain ⟨hnr, _, _, _, hsr⟩ := Sample.sound hp hr
    have hL' : (c.left.upper p:ℝ) ≤ c.middle.lower p := by exact_mod_cast hL
    have hR' : (c.right.upper p:ℝ) ≤ c.middle.lower p := by exact_mod_cast hR
    have H := score_le_bracket b hp' ⟨hRlo, hRc⟩
      ⟨by exact_mod_cast hlg, by exact_mod_cast (hlm.le.trans (hmr.le.trans hrc))⟩
      ⟨by exact_mod_cast (hlg.trans (hlm.le.trans hmr.le)), by exact_mod_cast hrc⟩
      (by exact_mod_cast hlm) (by exact_mod_cast hmr)
      (hsl.trans (hL'.trans hsm)) (hsr.trans (hR'.trans hsm))
    have hb := mul_le_mul_of_nonneg_left hcap hp'
    have hh := mul_le_mul_of_nonneg_left (add_le_add hnr.2 hfl.2) hp'
    have hbud : (1:ℝ)/2-(c.left.complement.lo:ℝ) +
        (p:ℝ)*((c.right.nearAngle.hi:ℝ)+(c.left.farAngle.hi:ℝ))/2 ≤ (limit:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).2 hbudget
      push_cast at h
      exact h
    rw [capacity_eq_complement] at H
    unfold score at H
    linarith [hcl.1]
  · have he := angleCheck_sound hcut
    push_cast at he
    have hcutu : (u:ℝ) < cut := by linarith [b.cut_ge, b.near_lt]
    have hRc' : (cut:ℝ) ≤ R := le_of_not_ge hRc
    have hmono := capacity_antitone b.near_pos.le
      (show (cut:ℝ) ∈ Ioi (u:ℝ) from hcutu)
      (show R ∈ Ioi (u:ℝ) from hcutu.trans_le hRc') hRc'
    rw [capacity_eq_complement (u:ℝ) (cut:ℝ)] at hmono
    have hmul := mul_le_mul_of_nonneg_left hh hp'
    have hbud : (1:ℝ)/2-(c.cutoffComplement.lo:ℝ)+(p:ℝ)*hcap ≤ (limit:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).2 hhigh
      push_cast at h
      exact h
    linarith [he.1]

end DiskCovering.N17.Lower.Energy.RadialArcPrice
