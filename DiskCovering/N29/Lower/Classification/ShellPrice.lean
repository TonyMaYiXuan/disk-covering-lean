module

public import DiskCovering.N29.Lower.Classification.NineDisk
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.ShellPrice
open scoped Classical
def q : ℚ := 451/100
def angleCap : ℚ := 2236/10000

structure Row where
  lo : ℚ
  hi : ℚ
  h : ℚ
  k : ℚ
  b : ℚ
  cosB : ℚ
  tangent : ℚ
deriving Repr, DecidableEq

def Row.test (v : Row) (m : ℕ) (p c : ℚ) : Bool :=
  decide (q-1 ≤ v.lo ∧ v.lo ≤ v.hi ∧ v.hi ≤ q ∧
    0 ≤ v.h ∧ v.h ≤ 1 ∧ 0 ≤ v.k ∧ v.k ≤ 1 ∧ 0 ≤ v.b ∧ v.b ≤ angleCap ∧
    2*(v.tangent-q*v.cosB)*v.lo+q^2-1-v.tangent^2 ≥ 0 ∧
    2*(v.tangent-q*v.cosB)*v.hi+q^2-1-v.tangent^2 ≥ 0 ∧
    min (m*v.h) v.k + p*v.b ≤ m*c+p*angleCap) &&
    Exact.Interval.RationalTrig.checkSinRadian v.h (1/(v.lo-1)) 2 &&
    Exact.Interval.RationalTrig.checkSinRadian v.k (2/v.lo) 2 &&
    Exact.Interval.RationalTrig.checkCosRadian v.b (-2) v.cosB

noncomputable def h (t : ℝ) := Real.arcsin (1/(t-1))
noncomputable def k (t : ℝ) := Real.arcsin (2/t)
noncomputable def beta (t : ℝ) := Real.arccos (((q:ℝ)^2+t^2-1)/(2*q*t))

theorem Row.bounds {v : Row} {p c : ℚ} {m : ℕ} (hc : v.test m p c = true)
    {t : ℝ} (ht : (v.lo:ℝ) ≤ t ∧ t ≤ v.hi) :
    ShellPrice.h t ≤ (v.h:ℝ) ∧ ShellPrice.k t ≤ (v.k:ℝ) ∧ beta t ≤ (v.b:ℝ) := by
  unfold Row.test at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hv,hs₀⟩,hk₀⟩,hb₀⟩ := hc
  obtain ⟨hlo,_,_,hh0,hh1,hk0,hk1,hb0,hb1,left,right,price⟩ := hv
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hs₀).1
  have hk' := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hk₀).1
  have hb' := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hb₀).2
  push_cast at hs hk' hb'
  have hl : 2 < (v.lo:ℝ) := by
    have hL : (q:ℝ)-1 ≤ v.lo := by exact_mod_cast hlo
    norm_num [q] at hL
    linarith
  have htt : 2 < t := hl.trans_le ht.1
  have asin_bound {x H : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (hH : 0 ≤ H ∧ H ≤ 1)
      (hstep : x ≤ Real.sin H) : Real.arcsin x ≤ H := by
    apply (Real.arcsin_le_iff_le_sin hx ?_).mpr hstep
    constructor <;> linarith [Real.pi_gt_three,hH.1,hH.2]
  have hh : ShellPrice.h t ≤ (v.h:ℝ) := by
    apply asin_bound
    · constructor
      · have pos := one_div_pos.mpr (sub_pos.mpr (by linarith only [htt] : 1 < t))
        linarith only [pos]
      · apply (div_le_iff₀ (by linarith)).mpr; linarith
    · exact_mod_cast And.intro hh0 hh1
    · apply le_trans _ hs
      exact one_div_le_one_div_of_le (by linarith) (by linarith [ht.1])
  have hK : ShellPrice.k t ≤ (v.k:ℝ) := by
    apply asin_bound
    · constructor
      · have pos := div_pos (by norm_num : (0:ℝ) < 2) (by linarith only [htt] : 0 < t)
        linarith only [pos]
      · apply (div_le_iff₀ (by linarith)).mpr; linarith
    · exact_mod_cast And.intro hk0 hk1
    · exact (div_le_div_of_nonneg_left (by norm_num) (by linarith) ht.1).trans hk'
  have hl' : 0 ≤ 2*((v.tangent:ℝ)-(q:ℝ)*v.cosB)*v.lo+(q:ℝ)^2-1-(v.tangent:ℝ)^2 := by exact_mod_cast left
  have hr' : 0 ≤ 2*((v.tangent:ℝ)-(q:ℝ)*v.cosB)*v.hi+(q:ℝ)^2-1-(v.tangent:ℝ)^2 := by exact_mod_cast right
  let a := 2*((v.tangent:ℝ)-(q:ℝ)*v.cosB)
  change 0 ≤ a*v.lo+(q:ℝ)^2-1-(v.tangent:ℝ)^2 at hl'
  change 0 ≤ a*v.hi+(q:ℝ)^2-1-(v.tangent:ℝ)^2 at hr'
  have hlin : 0 ≤ a*t+(q:ℝ)^2-1-(v.tangent:ℝ)^2 := by
    by_cases hz : 0 ≤ a
    · linarith only [hl',mul_le_mul_of_nonneg_left ht.1 hz]
    · linarith only [hr',mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hz)]
  have mt : 0 < 2*(q:ℝ)*t := mul_pos (by norm_num [q]) (by linarith)
  have rat : (v.cosB:ℝ) ≤ ((q:ℝ)^2+t^2-1)/(2*q*t) := by
    apply (le_div_iff₀ mt).mpr
    dsimp [a] at hlin
    nlinarith only [hlin,sq_nonneg (t-v.tangent)]
  have hb : beta t ≤ (v.b:ℝ) := by
    have hbounds : (v.b:ℝ) ≤ Real.pi := by
      have hb1' : (v.b:ℝ) ≤ (angleCap:ℝ) := by exact_mod_cast hb1
      norm_num [angleCap] at hb1'; linarith [Real.pi_gt_three]
    simpa only [beta,Real.arccos_cos (by exact_mod_cast hb0) hbounds] using
      Real.arccos_le_arccos (hb'.trans rat)
  exact ⟨hh,hK,hb⟩

theorem Row.sound {v : Row} {p c : ℚ} {m : ℕ} (hc : v.test m p c = true)
    (hp : 0 ≤ p) {t : ℝ} (ht : (v.lo:ℝ) ≤ t ∧ t ≤ v.hi) :
    beta t ≤ (angleCap:ℝ) ∧
    min ((m:ℝ)*ShellPrice.h t) (ShellPrice.k t)+(p:ℝ)*beta t ≤ (m:ℝ)*c+(p:ℝ)*angleCap := by
  obtain ⟨hh,hK,hb⟩ := Row.bounds hc ht
  unfold Row.test at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hv,_⟩,_⟩,_⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,_,hb1,_,_,price⟩ := hv
  have hprice : min ((m:ℝ)*v.h) (v.k:ℝ)+(p:ℝ)*v.b ≤ (m:ℝ)*c+(p:ℝ)*angleCap := by exact_mod_cast price
  exact ⟨hb.trans (by exact_mod_cast hb1),
    (add_le_add (min_le_min (mul_le_mul_of_nonneg_left hh (by positivity)) hK)
      (mul_le_mul_of_nonneg_left hb (by exact_mod_cast hp))).trans hprice⟩

end DiskCovering.N29.Lower.Classification.ShellPrice

namespace DiskCovering.N29.Lower.Classification.ShellPrice
inductive Tree where
  | leaf (r : Row)
  | split (cut : ℚ) (left right : Tree)
deriving Repr

def Tree.check (p c : ℚ) (M : ℕ) (lo hi : ℚ) : Tree → Bool
  | .leaf v => decide (v.lo = lo ∧ v.hi = hi ∧ ∀ j : Fin (M+1),v.test j.val p c = true)
  | .split cut l r => decide (lo ≤ cut ∧ cut ≤ hi) && l.check p c M lo cut && r.check p c M cut hi

theorem Tree.sound {p c : ℚ} (T : Tree) (M : ℕ) (hp : 0 ≤ p) (m : ℕ) (hm : m ≤ M)
    {lo hi : ℚ} {t : ℝ} (ht : (lo:ℝ) ≤ t ∧ t ≤ hi) (ck : T.check p c M lo hi = true) :
    beta t ≤ (angleCap:ℝ) ∧
    min ((m:ℝ)*ShellPrice.h t) (ShellPrice.k t)+(p:ℝ)*beta t ≤ (m:ℝ)*c+(p:ℝ)*angleCap := by
  induction T generalizing lo hi with
  | leaf v =>
    obtain ⟨hl,hh,ok⟩ := of_decide_eq_true ck
    exact Row.sound (ok ⟨m,by omega⟩) hp (by simpa only [hl,hh] using ht)
  | split mid l r il ir =>
    obtain ⟨ka,kr⟩ := Bool.and_eq_true_iff.mp ck
    obtain ⟨_,kl⟩ := Bool.and_eq_true_iff.mp ka
    by_cases hl : t ≤ (mid:ℝ)
    · exact il ⟨ht.1,hl⟩ kl
    · exact ir ⟨le_of_not_ge hl,ht.2⟩ kr

end DiskCovering.N29.Lower.Classification.ShellPrice
