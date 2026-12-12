module

public import DiskCovering.N16.Lower.Classification.TwoCoreChordSpan
public import DiskCovering.N16.Lower.Classification.OwnerRotation

@[expose] public section

/-! Consecutive owner widths in the actual cyclic boundary lift. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

/-- A forward shifted gap is the very same gap of the original lift. -/
theorem cyclicTurn_forward_gap_eq (B k j : ℕ) (a : ℕ → ℝ)
    (hk : k < B) (hj : j < B) (h0 : a 0 = 0) (hB : a B = 1) :
    cyclicTurn B k (j+1) false a - cyclicTurn B k j false a =
      a (cyclicTurnIndex B k j false + 1) - a (cyclicTurnIndex B k j false) := by
  let frame := cyclicMap B k hk false
  rw [cyclicTurn_eq B k (j+1) false a hk (by omega) h0 hB,
    cyclicTurn_eq B k j false a hk hj.le h0 hB,
    frame.turn_step a (by rw [hB, h0, zero_add]) ⟨j, hj⟩,
    cyclicTurnIndex_eq B k j false hk hj]
  rfl

/-- The shifted lift is the original forward turn to its actual final
anchor. This fixes the wrap by one full turn rather than changing owners. -/
theorem cyclicTurn_forward_eq_lift (B k j : ℕ) (a : ℕ → ℝ)
    (hk : k < B) (hj0 : 0 < j) (hj : j < B) (h0 : a 0 = 0) (hB : a B = 1) :
    cyclicTurn B k j false a = a ((k+j)%B)-a k+
      (if (k+j)%B < k then 1 else 0) := by
  by_cases hbefore : k+j < B
  · have hmod : (k+j)%B = k+j := Nat.mod_eq_of_lt hbefore
    simp [cyclicTurn,show k+j ≤ B by omega,hmod,show ¬k+j < k by omega]
  · have hge : B ≤ k+j := by omega
    have hlt : k+j-B < B := by omega
    have hmod : (k+j)%B = k+j-B := by
      rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt]
    have hwrap : k+j-B < k := by omega
    by_cases hseam : k+j = B
    · have hkpos : 0 < k := by omega
      simp [cyclicTurn,hseam,h0,hB,hkpos]
      ring
    · simp [cyclicTurn,show ¬k+j ≤ B by omega,hmod,hwrap]
      ring

def twoCoreOwnerBlock (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (m : ℕ) (j : Fin m) : Fin s.B := (finRotate s.B)^[j.val] i

def twoCoreOwnerBlockSet (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) (m : ℕ) :
    Finset (Fin s.B) := Finset.univ.image (twoCoreOwnerBlock ρ s i m)

theorem twoCoreOwnerBlock_injective (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (m : ℕ) (hm : m ≤ s.B) :
    Function.Injective (twoCoreOwnerBlock ρ s i m) := by
  intro j k h
  apply Fin.ext
  exact owner_rotation_injective i (by omega) (by omega) h

theorem twoCoreOwnerBlock_card (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (m : ℕ) (hm : m ≤ s.B) : (twoCoreOwnerBlockSet ρ s i m).card = m := by
  rw [twoCoreOwnerBlockSet,Finset.card_image_of_injective _ (twoCoreOwnerBlock_injective ρ s i m hm)]
  simp

/-- Any consecutive owner block has the summed width of the shifted lift,
including the right anchor of its final owner. -/
theorem twoCoreOwnerBlock_sum (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (m : ℕ) (hm : m ≤ s.B) :
    (∑ j ∈ twoCoreOwnerBlockSet ρ s i m, twoCoreArc ρ s j) =
      cyclicTurn s.B i.val m false (twoCoreBoundaryTurn ρ s) := by
  let u := fun j : ℕ => cyclicTurn s.B i.val j false (twoCoreBoundaryTurn ρ s)
  have hgap (j : Fin m) : twoCoreArc ρ s (twoCoreOwnerBlock ρ s i m j) =
      u (j.val+1)-u j.val := by
    let q := cyclicTurnIndex s.B i.val j.val false
    have hq : q < s.B := cyclicTurnIndex_lt s.B i.val j.val false i.isLt (by omega)
    have he : (⟨q,hq⟩ : Fin s.B) = twoCoreOwnerBlock ρ s i m j := by
      apply Fin.ext
      simp only [q,twoCoreOwnerBlock,finRotate_iterate_val]
      exact (cyclicTurnIndex_eq s.B i.val j.val false i.isLt (by omega)).trans rfl
    have ht : twoCoreArc ρ s ⟨q,hq⟩ =
        twoCoreBoundaryTurn ρ s (q+1)-twoCoreBoundaryTurn ρ s q := by
      simp only [twoCoreBoundaryTurn,dite_eq_left (show q+1 ≤ s.B by omega),
        dite_eq_left (show q ≤ s.B by omega)]
      exact twoCoreArc_eq_turn_gap ρ s ⟨q,hq⟩
    rw [←he,ht]
    exact (cyclicTurn_forward_gap_eq s.B i.val j.val (twoCoreBoundaryTurn ρ s)
      i.isLt (by omega) (twoCoreBoundaryTurn_first ρ s) (twoCoreBoundaryTurn_last ρ s)).symm
  rw [twoCoreOwnerBlockSet,Finset.sum_image (twoCoreOwnerBlock_injective ρ s i m hm).injOn]
  simp_rw [hgap]
  have hzero : u 0 = 0 := cyclicTurn_first s.B i.val false (twoCoreBoundaryTurn ρ s) i.isLt
  change (∑ j : Fin m, (u (j.val+1)-u j.val)) = u m
  rw [Fin.sum_univ_eq_sum_range (fun j => u (j+1)-u j) m,
    Finset.sum_range_sub,hzero,sub_zero]

/-- The summed block width is the forward turn to its actual next anchor. -/
theorem twoCoreOwnerBlock_forward (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (m : ℕ) (hm0 : 0 < m) (hm : m < s.B) :
    (∑ j ∈ twoCoreOwnerBlockSet ρ s i m, twoCoreArc ρ s j) =
      twoCoreForwardTurn ρ s i ((finRotate s.B)^[m] i) := by
  rw [twoCoreOwnerBlock_sum ρ s i m (by omega),twoCore_forwardTurn_eq_lift,
    finRotate_iterate_val]
  exact cyclicTurn_forward_eq_lift s.B i.val m (twoCoreBoundaryTurn ρ s)
    i.isLt hm0 hm (twoCoreBoundaryTurn_first ρ s)
    (twoCoreBoundaryTurn_last ρ s)

end
end DiskCovering.N16.Lower.Classification
