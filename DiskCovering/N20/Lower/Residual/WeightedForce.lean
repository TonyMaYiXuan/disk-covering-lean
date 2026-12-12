module

public import DiskCovering.N20.Lower.Residual.ForceSoundness

@[expose] public section

/-! Force separation with per-rod path lengths.  A zero-length routed rod
may still carry a nonzero force; its work is zero, while its original norm
certificate remains independently checked. -/

namespace DiskCovering.N20.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_nonneg vsub)
open scoped BigOperators

def weightedNorm (c : ForceCertificate) (weight : RodForce → ℕ) : ℕ :=
  (c.rods.map (fun e => e.normBound * weight e)).sum

def weightedMarginCheck (c : ForceCertificate) (weight : RodForce → ℕ) : Bool :=
  decide (27084817843999 * (weightedNorm c weight : ℤ) * 10000 < c.lowerNumerator)

theorem integer_force_work_upper_weighted (rods : List RodForce)
    (weight : RodForce → ℕ) (z : ℕ → Point) {r : ℝ} (hr : 0 ≤ r)
    (hnorm : ∀ e ∈ rods, e.force.sq ≤ (e.normBound : ℤ)^2)
    (hrods : ∀ e ∈ rods,
      length (vsub (z e.source) (z e.target)) ≤ r * (weight e : ℝ)) :
    (rods.map (fun e => dot e.force.real (vsub (z e.source) (z e.target)))).sum ≤
      r * (((rods.map (fun e => e.normBound * weight e)).sum : ℕ) : ℝ) := by
  induction rods with
  | nil => simp
  | cons e rods ih =>
    have hn := intPoint_length_le e.force e.normBound (hnorm e (by simp))
    have hb := hrods e (by simp)
    have hw : (0 : ℝ) ≤ (weight e : ℝ) := Nat.cast_nonneg _
    have he : dot e.force.real (vsub (z e.source) (z e.target)) ≤
        r * ((e.normBound * weight e : ℕ) : ℝ) := by
      calc
        _ ≤ length e.force.real * length (vsub (z e.source) (z e.target)) :=
          dot_le_length_mul _ _
        _ ≤ length e.force.real * (r * (weight e : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (length_nonneg _)
        _ ≤ (e.normBound : ℝ) * (r * (weight e : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (mul_nonneg hr hw)
        _ = _ := by push_cast; ring
    have ht := ih (fun a ha => hnorm a (by simp [ha]))
      (fun a ha => hrods a (by simp [ha]))
    simpa only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add] using add_le_add he ht

theorem ForceCertificate.real_work_upper_weighted (c : ForceCertificate) (h : c.Valid)
    (weight : RodForce → ℕ) (z : ℕ → Point) {r : ℝ} (hr : 0 ≤ r)
    (hrods : ∀ e ∈ c.rods,
      length (vsub (z e.source) (z e.target)) ≤ r * (weight e : ℝ)) :
    (∑ i ∈ Finset.range 58, dot (c.div i).real (z i)) ≤
      r * (weightedNorm c weight : ℝ) := by
  obtain ⟨_,_,_,_,he,_,_,_,_⟩ := h
  have hid := integer_force_work_identity c.rods z
    (fun e hem => ⟨(he e hem).1, (he e hem).2.1⟩)
  rw [show (∑ i ∈ Finset.range 58, dot (c.div i).real (z i)) =
      (c.rods.map (fun e => dot e.force.real (vsub (z e.source) (z e.target)))).sum
      from hid]
  exact integer_force_work_upper_weighted c.rods weight z hr
    (fun e hem => (he e hem).2.2) hrods

/-- The leaf's original divergence and cap lower bound are unchanged by
rerouting.  Only the upper work budget is recomputed from actual target paths.
The strict inequality is checked separately for every leaf. -/
theorem ForceCertificate.excludes_weighted (c : ForceCertificate) (h : c.Valid)
    (weight : RodForce → ℕ) (hmargin : weightedMarginCheck c weight = true)
    (z : ℕ → Point) (hbase : z 0 = (1,0))
    (hunit : ∀ i : Fin c.caps.length, length (z (i.val+1)) = 1)
    (hcap : ∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤
        1000 * dot (c.caps.get i).normal.real (z (i.val+1)))
    (hrods : ∀ e ∈ c.rods, length (vsub (z e.source) (z e.target)) ≤
      ((27084817843999 : ℝ)/10^14) * (weight e : ℝ)) : False := by
  have hl := c.real_work_lower h z hbase hunit hcap
  have hu := c.real_work_upper_weighted h weight z (by norm_num) hrods
  unfold weightedMarginCheck at hmargin
  have hm : 27084817843999 * (weightedNorm c weight : ℤ) * 10000 <
      c.lowerNumerator := of_decide_eq_true hmargin
  have hmR : (27084817843999 : ℝ) * (weightedNorm c weight : ℝ) * 10000 <
      (c.lowerNumerator : ℝ) := by exact_mod_cast hm
  have hscaled : (c.lowerNumerator : ℝ) ≤
      (27084817843999 : ℝ) * (weightedNorm c weight : ℝ) * 10000 := by
    calc
      _ ≤ (10^18 : ℝ) * ∑ i ∈ Finset.range 58, dot (c.div i).real (z i) := hl
      _ ≤ (10^18 : ℝ) *
          (((27084817843999 : ℝ)/10^14) * (weightedNorm c weight : ℝ)) :=
        mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = _ := by ring
  exact (not_lt_of_ge hscaled) hmR

end DiskCovering.N20.Lower.Residual.Forest
