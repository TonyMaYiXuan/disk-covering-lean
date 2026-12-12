module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePotentials
public import DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
public import DiskCovering.N19.Lower.Energy.Scalar.B14Finite

@[expose] public section

/-! Exact summation of the three staircase budgets on the original cycle.
Every radial potential is counted once at its original inner center, and
every selected boundary responsibility is counted once at its actual owner.
For a repeated owner the block start is obtained from `FilledCircle.owner_blocks`;
the second occurrence is removed only after proving that all remaining
owner labels are distinct and their image is the full used-owner set. -/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.RadialResource DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity DiskCovering.N19.Lower.Energy.Scalar.StaircasePotentials
open scoped Classical BigOperators
noncomputable section

def average {ρ : ℝ} (raw : RawCircle ρ) (φ : Fin raw.k → ℝ) (j : Fin raw.k) : ℝ :=
  (φ j + φ (raw.next j)) / 2

def ordinary {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k) : Finset (Fin raw.k) :=
  (Finset.univ.erase start).erase (raw.next start)

def representatives {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k) : Finset (Fin raw.k) :=
  Finset.univ.erase (raw.next start)

theorem sum_average {ρ : ℝ} (raw : RawCircle ρ) (φ : Fin raw.k → ℝ) :
    (∑ j : Fin raw.k, average raw φ j) = ∑ j : Fin raw.k, φ j := by
  let e : Fin raw.k ≃ Fin raw.k := Equiv.ofBijective raw.next
    ⟨DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_injective raw, DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_surjective raw⟩
  have hrot : (∑ j : Fin raw.k, φ (raw.next j)) = ∑ j : Fin raw.k, φ j :=
    Equiv.sum_comp e φ
  calc
    _ = ((∑ j : Fin raw.k, φ j) + (∑ j : Fin raw.k, φ (raw.next j))) / 2 := by
      simp only [average]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hrot]; ring

theorem sum_split {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k) (f : Fin raw.k → ℝ) :
    (∑ j ∈ ordinary raw start, f j) + f start + f (raw.next start) = ∑ j : Fin raw.k, f j := by
  have hn : raw.next start ∈ (Finset.univ : Finset (Fin raw.k)).erase start := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_ne raw start
  have h₀ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ start)
  have h₁ := Finset.sum_erase_add (Finset.univ.erase start) f hn
  change (∑ j ∈ ordinary raw start, f j) + f (raw.next start) = _ at h₁
  linarith

theorem ordinary_card {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k) :
    (ordinary raw start).card = raw.k - 2 := by
  have hn : raw.next start ∈ (Finset.univ : Finset (Fin raw.k)).erase start := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_ne raw start
  rw [ordinary, Finset.card_erase_of_mem hn, Finset.card_erase_of_mem (Finset.mem_univ start)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem split_average {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k) (φ : Fin raw.k → ℝ) :
    (∑ j ∈ ordinary raw start, average raw φ j) +
      (φ start + φ (raw.next (raw.next start))) / 2 + φ (raw.next start) =
      ∑ j : Fin raw.k, φ j := by
  have h := sum_split raw start (average raw φ)
  rw [sum_average] at h
  dsimp [average] at h ⊢
  linarith

theorem exists_repeat_start {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hK : raw.supportCount + 1 = raw.k) :
    ∃ start : Fin raw.k, raw.supportOwner (raw.next start) = raw.supportOwner start := by
  have hn : ¬ Function.Injective raw.supportOwner := by
    intro hi
    have hc := Finset.card_image_of_injective (Finset.univ : Finset (Fin raw.k)) hi
    change raw.supportCount = _ at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨start, len, hlen, hblock⟩ := filled.owner_blocks (raw.supportOwner i)
  obtain ⟨ti, hti, hi⟩ := (hblock i).mp rfl
  obtain ⟨tj, htj, hj⟩ := (hblock j).mp hij.symm
  have htwo : 2 ≤ len := by
    by_contra hnot
    have hti0 : ti = 0 := by omega
    have htj0 : tj = 0 := by omega
    rw [hti0] at hi
    rw [htj0] at hj
    have he : i = j := Fin.ext (hi.trans hj.symm)
    exact hne he
  have hs : raw.supportOwner start = raw.supportOwner i :=
    (hblock start).mpr ⟨0, by omega, by simp [Nat.mod_eq_of_lt start.isLt]⟩
  have hsnext : raw.supportOwner (raw.next start) = raw.supportOwner i :=
    (hblock (raw.next start)).mpr ⟨1, by omega, rfl⟩
  exact ⟨start, hsnext.trans hs.symm⟩

theorem representatives_image {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k)
    (hs : raw.supportOwner (raw.next start) = raw.supportOwner start) :
    (representatives raw start).image raw.supportOwner = Finset.univ.image raw.supportOwner := by
  apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
  intro o ho
  obtain ⟨j, _hj, hjo⟩ := Finset.mem_image.mp ho
  by_cases hj : j = raw.next start
  · subst j
    apply Finset.mem_image.mpr
    refine ⟨start, ?_, hs.symm.trans hjo⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_ne raw start).symm
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hjo⟩

theorem representatives_injective {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k)
    (hs : raw.supportOwner (raw.next start) = raw.supportOwner start)
    (hK : raw.supportCount + 1 = raw.k) :
    Set.InjOn raw.supportOwner (representatives raw start) := by
  apply Finset.card_image_iff.mp
  rw [representatives_image raw start hs]
  change raw.supportCount = (representatives raw start).card
  simp only [representatives, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem repeat_arc_sum {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k)
    (hs : raw.supportOwner (raw.next start) = raw.supportOwner start)
    (hK : raw.supportCount + 1 = raw.k) :
    (∑ o ∈ Finset.univ.image raw.supportOwner, raw.arc o) =
      (∑ j ∈ ordinary raw start, raw.arc (raw.supportOwner j)) + raw.arc (raw.supportOwner start) := by
  rw [← representatives_image raw start hs,
    Finset.sum_image (representatives_injective raw start hs hK)]
  have hm : start ∈ representatives raw start := by
    simp only [representatives, Finset.mem_erase, Finset.mem_univ, and_true]
    exact (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_ne raw start).symm
  have he : (representatives raw start).erase start = ordinary raw start := by
    ext j
    simp only [representatives, ordinary, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm
  have hsum := Finset.sum_erase_add (representatives raw start)
    (fun j => raw.arc (raw.supportOwner j)) hm
  rw [he] at hsum
  exact hsum.symm

theorem selected_resource {ρ : ℝ} (raw : RawCircle ρ) :
    1 - ((raw.B : ℝ) - (raw.supportCount : ℝ)) * Aplus <
      ∑ o ∈ Finset.univ.image raw.supportOwner, raw.arc o := by
  have hKle : raw.supportCount ≤ raw.k := by
    simpa only [Classification.Model.RawCircle.supportCount, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin raw.k))) (f := raw.supportOwner))
  have hsmall : raw.supportCount < raw.B := by
    have := raw.cycle_le
    have := raw.site_budget
    have := raw.boundary_min
    omega
  have h := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw (Finset.univ.image raw.supportOwner) hsmall
  have hpos : (0 : ℝ) < (raw.B : ℝ) - (raw.supportCount : ℝ) := by
    have hh : (raw.supportCount : ℝ) < (raw.B : ℝ) := by exact_mod_cast hsmall
    linarith
  have hA := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt_Aplus
  change 1 - ((raw.B : ℝ) - (raw.supportCount : ℝ)) * A < _ at h
  nlinarith

theorem all_arc_resource {ρ : ℝ} (raw : RawCircle ρ) (hK : raw.supportCount = raw.k) :
    1 - ((raw.B : ℝ) - (raw.supportCount : ℝ)) * Aplus <
      ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
  have h := selected_resource raw
  rw [Finset.sum_image (DiskCovering.N19.Lower.Energy.Scalar.B14Finite.owner_injective raw hK).injOn] at h
  exact h

theorem repeat_arc_resource {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k)
    (hs : raw.supportOwner (raw.next start) = raw.supportOwner start)
    (hK : raw.supportCount + 1 = raw.k) :
    1 - ((raw.B : ℝ) - (raw.supportCount : ℝ)) * Aplus <
      (∑ j ∈ ordinary raw start, raw.arc (raw.supportOwner j)) + raw.arc (raw.supportOwner start) := by
  have h := selected_resource raw
  rw [repeat_arc_sum raw start hs hK] at h
  exact h

theorem all_payments {ρ : ℝ} (raw : RawCircle ρ) (φ : Fin raw.k → ℝ) (p c : ℝ)
    (hpay : ∀ j, signedEdge raw j + average raw φ j + p * raw.arc (raw.supportOwner j) ≤ c) :
    (∑ j : Fin raw.k, signedEdge raw j) + (∑ j : Fin raw.k, φ j) +
      p * (∑ j : Fin raw.k, raw.arc (raw.supportOwner j)) ≤ (raw.k : ℝ) * c := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpay j)
  simpa only [Finset.sum_add_distrib, sum_average, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

theorem repeat_payments {ρ : ℝ} (raw : RawCircle ρ) (start : Fin raw.k)
    (φ : Fin raw.k → ℝ) (p cF cBlock : ℝ)
    (hpay : ∀ j ∈ ordinary raw start,
      signedEdge raw j + average raw φ j + p * raw.arc (raw.supportOwner j) ≤ cF)
    (hblock : signedEdge raw start + signedEdge raw (raw.next start) +
      (φ start + φ (raw.next (raw.next start))) / 2 + φ (raw.next start) +
      p * raw.arc (raw.supportOwner start) ≤ cBlock) :
    (∑ j : Fin raw.k, signedEdge raw j) + (∑ j : Fin raw.k, φ j) +
      p * ((∑ j ∈ ordinary raw start, raw.arc (raw.supportOwner j)) +
        raw.arc (raw.supportOwner start)) ≤ (ordinary raw start).card * cF + cBlock := by
  have hsum := Finset.sum_le_sum hpay
  calc
    _ = (∑ j ∈ ordinary raw start,
        (signedEdge raw j + average raw φ j + p * raw.arc (raw.supportOwner j))) +
        (signedEdge raw start + signedEdge raw (raw.next start) +
          (φ start + φ (raw.next (raw.next start))) / 2 + φ (raw.next start) +
          p * raw.arc (raw.supportOwner start)) := by
      rw [← sum_split raw start (signedEdge raw), ← split_average raw start φ]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ ≤ _ := by simpa using add_le_add hsum hblock

/-- These are actual original-edge payments.  Their providers may use the
source row at an upper radial endpoint directly; no abstract radial
monotonicity assumption is needed by the summation. -/
theorem exclude_b12k7 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 12) (hk : raw.k = 7) (hK : raw.supportCount = 7)
    (hpay : ∀ j, signedEdge raw j +
      average raw (fun i => phi7 (cycleRadius raw i)) j +
      (7 / 2) * raw.arc (raw.supportOwner j) ≤ 45183 / 100000) : False := by
  have h := all_payments raw (fun i => phi7 (cycleRadius raw i))
    (7 / 2) (45183 / 100000) hpay
  have hturn := one_le_sum_signedEdge raw
  have hradial := resource7 raw filled
  have harc := all_arc_resource raw (hK.trans hk.symm)
  have hkr : (raw.k : ℝ) = 7 := by exact_mod_cast hk
  rw [hkr] at h
  norm_num [hB, hK, Aplus] at harc
  linarith

theorem exclude_b13k5 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 13) (hk : raw.k = 6) (hK : raw.supportCount = 5)
    (hpay : ∀ j, signedEdge raw j +
      average raw (fun i => phi5 (cycleRadius raw i)) j +
      (17 / 15) * raw.arc (raw.supportOwner j) ≤ 6393 / 25000)
    (hblock : ∀ j, raw.supportOwner (raw.next j) = raw.supportOwner j →
      signedEdge raw j + signedEdge raw (raw.next j) +
      (phi5 (cycleRadius raw j) + phi5 (cycleRadius raw (raw.next (raw.next j)))) / 2 +
      phi5 (cycleRadius raw (raw.next j)) + (17 / 15) * raw.arc (raw.supportOwner j) ≤
        12119 / 100000 + 10827 / 50000) : False := by
  have hK' : raw.supportCount + 1 = raw.k := by omega
  obtain ⟨start, hs⟩ := exists_repeat_start raw filled hK'
  have h := repeat_payments raw start (fun i => phi5 (cycleRadius raw i))
    (17 / 15) (6393 / 25000) (12119 / 100000 + 10827 / 50000)
    (fun j _ => hpay j) (hblock start hs)
  have hc : (ordinary raw start).card = 4 := by rw [ordinary_card, hk]
  rw [hc] at h
  have hturn := one_le_sum_signedEdge raw
  have hradial := resource5 raw filled
  have harc := repeat_arc_resource raw start hs hK'
  norm_num [hB, hK, Aplus] at harc
  norm_num at h
  linarith

theorem exclude_b12k6 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 12) (hk : raw.k = 7) (hK : raw.supportCount = 6)
    (hpay : ∀ j, signedEdge raw j +
      average raw (fun i => phi6 (cycleRadius raw i)) j +
      (23093 / 10000) * raw.arc (raw.supportOwner j) ≤ 34879 / 100000)
    (hblock : ∀ j, raw.supportOwner (raw.next j) = raw.supportOwner j →
      signedEdge raw j + signedEdge raw (raw.next j) +
      (phi6 (cycleRadius raw j) + phi6 (cycleRadius raw (raw.next (raw.next j)))) / 2 +
      phi6 (cycleRadius raw (raw.next j)) + (23093 / 10000) * raw.arc (raw.supportOwner j) ≤
        4481 / 10000) : False := by
  have hK' : raw.supportCount + 1 = raw.k := by omega
  obtain ⟨start, hs⟩ := exists_repeat_start raw filled hK'
  have h := repeat_payments raw start (fun i => phi6 (cycleRadius raw i))
    (23093 / 10000) (34879 / 100000) (4481 / 10000)
    (fun j _ => hpay j) (hblock start hs)
  have hc : (ordinary raw start).card = 5 := by rw [ordinary_card, hk]
  rw [hc] at h
  have hturn := one_le_sum_signedEdge raw
  have hradial := resource6 raw filled
  have harc := repeat_arc_resource raw start hs hK'
  norm_num [hB, hK, Aplus] at harc
  norm_num at h
  linarith

end
end DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets
