module

public import DiskCovering.N16.Lower.Classification.TwoCoreArcBudget
public import DiskCovering.N16.Lower.Classification.TwoCoreInnerTotalTurn

@[expose] public section

/-! Shared bookkeeping for an actual cap and injectively supported core
edges. It applies equally to three-owner ears and other short caps. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- Remove the cap and the guards from the same set of actual owners.
`q` counts the unselected owners before accounting for overlap. -/
theorem twoCore_cap_outside_guard_lower (ρ : ℝ) (s : TwoCoreInput ρ)
    {n : ℕ} (cap : Finset (Fin s.B)) (guard : Fin n → Fin s.B)
    (hinj : Function.Injective guard) (q : ℕ) (hcount : s.B = cap.card+n+q) :
    let inside := Finset.univ.filter (fun i : Fin n => guard i ∈ cap)
    1-(∑ j ∈ cap, twoCoreArc ρ s j)-
        ((q+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ i ∈ Finset.univ \ inside, twoCoreArc ρ s (guard i) := by
  classical
  let guards := (Finset.univ : Finset (Fin n)).image guard
  let inside := (Finset.univ : Finset (Fin n)).filter (fun i => guard i ∈ cap)
  let outside := (Finset.univ : Finset (Fin n)).filter (fun i => guard i ∉ cap)
  have hinImage : inside.image guard = cap ∩ guards := by
    ext j
    simp only [inside,guards,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_inter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,⟨i,rfl⟩⟩
    · rintro ⟨hj,i,rfl⟩
      exact ⟨i,hj,rfl⟩
  have hinter : (cap ∩ guards).card = inside.card := by
    have h := Finset.card_image_of_injective inside hinj
    rw [hinImage] at h
    exact h
  have hguards : guards.card = n := by
    dsimp [guards]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hunion := Finset.card_union_add_card_inter cap guards
  rw [hinter,hguards] at hunion
  have hremaining : s.B-(cap ∪ guards).card = q+inside.card := by omega
  have houtsideEq : (Finset.univ : Finset (Fin n)) \ inside = outside := by
    ext i
    simp [inside,outside]
  have houtImage : outside.image guard = guards \ cap := by
    ext j
    simp only [outside,guards,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_sdiff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hj⟩
      exact ⟨i,hj,rfl⟩
  have hdisj : Disjoint cap (guards \ cap) := by
    apply Finset.disjoint_left.mpr
    intro j hj hnot
    exact (Finset.mem_sdiff.mp hnot).2 hj
  have hunionEq : cap ∪ (guards \ cap) = cap ∪ guards := by
    ext j
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hsum : (∑ j ∈ cap ∪ guards, twoCoreArc ρ s j) =
      (∑ j ∈ cap, twoCoreArc ρ s j)+
        ∑ i ∈ outside, twoCoreArc ρ s (guard i) := by
    rw [←hunionEq,Finset.sum_union hdisj,←houtImage,Finset.sum_image hinj.injOn]
  have h := twoCore_selected_arc_lower ρ s (cap ∪ guards)
  rw [hremaining,hsum] at h
  change 1-(∑ j ∈ cap, twoCoreArc ρ s j)-
      ((q+inside.card : ℕ) : ℝ)*(9974/100000) ≤
    ∑ i ∈ Finset.univ \ inside, twoCoreArc ρ s (guard i)
  rw [houtsideEq]
  linarith

/-- A block may be charged by its net increment (e.g. W for two adjacent
supported edges), while all remaining edges are charged individually. -/
theorem winding_block_strict_price {n : ℕ}
    (increment price : Fin n → ℝ) (inside : Finset (Fin n)) (blockPrice : ℝ)
    (houtside : ∃ i : Fin n, i ∉ inside)
    (hturn : 2*Real.pi ≤ |∑ i : Fin n, increment i|)
    (hblock : |∑ i ∈ inside, increment i| ≤ 2*Real.pi*blockPrice)
    (hprice : ∀ i ∉ inside, |increment i| < 2*Real.pi*price i) :
    1 < blockPrice + ∑ i ∈ Finset.univ \ inside, price i := by
  classical
  let outside := (Finset.univ : Finset (Fin n)) \ inside
  obtain ⟨w,hw⟩ := houtside
  have hmem : w ∈ outside := by simp [outside,hw]
  have hsum := Finset.sum_lt_sum
    (fun i (hi : i ∈ outside) => le_of_lt (hprice i (Finset.mem_sdiff.mp hi).2))
    ⟨w,hmem,hprice w hw⟩
  have hfactor : (∑ i ∈ outside, 2*Real.pi*price i) =
      2*Real.pi*(∑ i ∈ outside, price i) := by rw [Finset.mul_sum]
  rw [hfactor] at hsum
  have hpartition : (∑ i : Fin n, increment i) =
      (∑ i ∈ inside, increment i) + ∑ i ∈ outside, increment i := by
    have hh : (∑ i ∈ outside, increment i) + (∑ i ∈ inside, increment i) =
        ∑ i : Fin n, increment i := by
      dsimp [outside]
      rw [Finset.sum_sdiff (Finset.subset_univ inside)]
    linarith
  have habs := Finset.abs_sum_le_sum_abs increment outside
  have htri := abs_add_le (∑ i ∈ inside, increment i) (∑ i ∈ outside, increment i)
  rw [←hpartition] at htri
  have htotal : 2*Real.pi < 2*Real.pi*(blockPrice+∑ i ∈ outside, price i) := by
    nlinarith
  by_contra hn
  have hnon : 0 ≤ (2*Real.pi)*(1-(blockPrice+∑ i ∈ outside, price i)) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

end
end DiskCovering.N16.Lower.Classification
