module

public import DiskCovering.N18.Lower.Classification.CapacityMonotone

@[expose] public section

/-! A finite chain of closed intervals covers [0,A]. Each lower endpoint is
evaluated by an exact Sample certificate; proven antitonicity bounds every
interior value. The last interval may extend past the physical endpoint, but
soundness is only asserted at points of the original physical domain. -/

namespace DiskCovering.N18.Lower.Classification.CapacityPartition

open DiskCovering.N18.Lower.Classification.Capacity Exact.Interval

def check (kind : Kind) (price intercept left right : ℚ) : List Sample → Bool
  | [] => false
  | s :: tail =>
      (decide (s.kind = kind ∧ s.arc = left ∧ 0 ≤ price ∧ left ≤ right) &&
      s.check) &&
      match tail with
      | [] => decide (s.result.hi + price * right < intercept)
      | next :: rest =>
          decide (left ≤ next.arc ∧ next.arc ≤ right ∧
            s.result.hi + price * next.arc < intercept) &&
          check kind price intercept next.arc right (next :: rest)

private theorem interval_sound (s : Sample) {kind : Kind}
    {price intercept right a : ℝ} (hk : s.kind = kind)
    (hs : s.check = true) (hp : 0 ≤ price)
    (hlo : (s.arc : ℝ) ≤ a) (hhi : a ≤ right)
    (ha : a ∈ domain kind)
    (hgap : (s.result.hi : ℝ) + price * right < intercept) :
    value kind a + price * a < intercept := by
  have hv := s.sound hs
  have hm := s.in_domain hs
  rw [hk] at hv hm
  have hmono := value_antitone kind hm ha hlo
  have hpay := mul_le_mul_of_nonneg_left hhi hp
  linarith [hv.2]

theorem sound (kind : Kind) (price intercept left right : ℚ) (samples : List Sample)
    (hc : check kind price intercept left right samples = true) :
    ∀ a ∈ domain kind, (left : ℝ) ≤ a → a ≤ (right : ℝ) →
      value kind a + (price : ℝ) * a < (intercept : ℝ) := by
  induction samples generalizing left with
  | nil => simp [check] at hc
  | cons s tail ih =>
      have hc' : (decide (s.kind = kind ∧ s.arc = left ∧ 0 ≤ price ∧ left ≤ right) &&
          s.check) = true ∧
          (match tail with
           | [] => decide (s.result.hi + price * right < intercept)
           | next :: rest =>
               decide (left ≤ next.arc ∧ next.arc ≤ right ∧
                 s.result.hi + price * next.arc < intercept) &&
               check kind price intercept next.arc right (next :: rest)) = true := by
        cases tail <;> simpa only [check, Bool.and_eq_true] using hc
      simp only [Bool.and_eq_true] at hc'
      rcases hc' with ⟨⟨hhead, hs⟩, htail⟩
      have head : s.kind = kind ∧ s.arc = left ∧ 0 ≤ price ∧ left ≤ right :=
        of_decide_eq_true hhead
      obtain ⟨hk, harc, hp, _hlr⟩ := head
      intro a ha hal har
      have halo : (s.arc : ℝ) ≤ a := by simpa [harc] using hal
      have hpR : (0 : ℝ) ≤ (price : ℝ) := by exact_mod_cast hp
      cases tail with
      | nil =>
          have hg : s.result.hi + price * right < intercept := of_decide_eq_true htail
          exact interval_sound s hk hs hpR halo har ha (by exact_mod_cast hg)
      | cons next rest =>
          simp only [Bool.and_eq_true] at htail
          have hstep : left ≤ next.arc ∧ next.arc ≤ right ∧
              s.result.hi + price * next.arc < intercept := of_decide_eq_true htail.1
          rcases le_total a (next.arc : ℝ) with hleft | hright
          · exact interval_sound s hk hs hpR halo hleft ha (by exact_mod_cast hstep.2.2)
          · exact ih next.arc htail.2 a ha hright har

end DiskCovering.N18.Lower.Classification.CapacityPartition
