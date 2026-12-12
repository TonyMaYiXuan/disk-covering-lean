module

public import DiskCovering.N29.Lower.Classification.ShellPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.ShellPrice

def Tree.profile (p c d lo hi : ℚ) : Tree → Bool
  | .leaf v => decide (v.lo=lo ∧ v.hi=hi ∧ v.h+p*v.b ≤ c+p*angleCap ∧
      v.k+p*v.b ≤ d+p*angleCap) && v.test 0 0 0
  | .split x l r => l.profile p c d lo x && r.profile p c d x hi

theorem Tree.profile_sound {p c d : ℚ} (T : Tree) (hp : 0 ≤ p) {lo hi : ℚ} {t : ℝ}
    (ht : (lo:ℝ)≤t ∧ t≤hi) (ck : T.profile p c d lo hi=true) :
    beta t ≤ (angleCap:ℝ) ∧ h t+(p:ℝ)*beta t ≤ (c:ℝ)+p*angleCap ∧
    k t+(p:ℝ)*beta t ≤ (d:ℝ)+p*angleCap := by
  induction T generalizing lo hi with
  | leaf v =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ck
    obtain ⟨hlo,hhi,hs,hk⟩ := of_decide_eq_true ha
    have hv : (v.lo:ℝ) ≤ t ∧ t ≤ v.hi := by simpa only [hlo,hhi] using ht
    obtain ⟨h₁,h₂,h₃⟩ := Row.bounds hb hv
    have fee := mul_le_mul_of_nonneg_left h₃ (by exact_mod_cast hp : 0 ≤ (p:ℝ))
    refine ⟨(Row.sound hb (by norm_num) hv).1,?_,?_⟩
    · exact (add_le_add h₁ fee).trans (by exact_mod_cast hs)
    · exact (add_le_add h₂ fee).trans (by exact_mod_cast hk)
  | split x l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ck
    by_cases h : t ≤ (x:ℝ)
    · exact il ⟨ht.1,h⟩ hl
    · exact ir ⟨le_of_not_ge h,ht.2⟩ hr

end DiskCovering.N29.Lower.Classification.ShellPrice
