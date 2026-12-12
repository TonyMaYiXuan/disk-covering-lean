module

public import DiskCovering.N16.Lower.Classification.TwoCoreEarBudget

@[expose] public section

/-! The three rational winding contradictions for two actual B12 ears.
Geometry supplies the arc and Q/F price hypotheses; no ear enumeration is
part of these reusable arithmetic lemmas. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators

noncomputable section

private theorem pair_outside_nonempty (i j : Fin 4) :
    ∃ k : Fin 4, k ∉ ({i,j} : Finset (Fin 4)) := by
  by_contra h
  push Not at h
  have hfull : ({i,j} : Finset (Fin 4)) = Finset.univ := Finset.eq_univ_of_forall h
  have hcard : ({i,j} : Finset (Fin 4)).card ≤ 2 := by
    calc
      _ ≤ ({j} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  rw [hfull] at hcard
  simp at hcard

private theorem pair_outside_card (i j : Fin 4) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin 4)) \ {i,j}).card = 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hij]

/-- Two disjoint ears each with one guard contradict the winding budget. -/
theorem four_core_disjoint_two_ear_contradiction
    (increment guardArc : Fin 4 → ℝ) (i j : Fin 4) (hij : i ≠ j) (w₁ w₂ : ℝ)
    (houtside : 1-w₁-w₂-4*(9974/100000 : ℝ) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin 4)) \ {i,j}, guardArc k)
    (hturn : 2*Real.pi ≤ |∑ k : Fin 4, increment k|)
    (hQ₁ : |increment i| < 2*Real.pi*(865/1000-3*w₁))
    (hQ₂ : |increment j| < 2*Real.pi*(865/1000-3*w₂))
    (hF : ∀ k ∉ ({i,j} : Finset (Fin 4)),
      |increment k| < 2*Real.pi*(19/40-3*guardArc k)) : False := by
  classical
  let inside : Finset (Fin 4) := {i,j}
  let outside := (Finset.univ : Finset (Fin 4)) \ inside
  have hblock : |∑ k ∈ inside, increment k| ≤
      2*Real.pi*(2*(865/1000)-(3:ℝ)*(w₁+w₂)) := by
    have htri := abs_add_le (increment i) (increment j)
    simp [inside,hij]
    nlinarith
  have hp := winding_block_strict_price increment (fun k => 19/40-3*guardArc k)
    inside (2*(865/1000)-(3:ℝ)*(w₁+w₂)) (pair_outside_nonempty i j)
    hturn hblock hF
  have hcount : outside.card = 2 := pair_outside_card i j hij
  have hsum : (∑ k ∈ outside, ((19/40 : ℝ)-3*guardArc k)) =
      2*(19/40 : ℝ)-3*(∑ k ∈ outside, guardArc k) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [hcount]
  change 1 < _ + ∑ k ∈ outside, ((19/40 : ℝ)-3*guardArc k) at hp
  rw [hsum] at hp
  change 1-w₁-w₂-4*(9974/100000 : ℝ) ≤ ∑ k ∈ outside, guardArc k at houtside
  nlinarith

/-- Shared endpoint and shared guard: average the two Q bounds, then use
the six-rod bound for the union of the two ears. -/
theorem four_core_shared_guard_two_ear_contradiction
    (increment guardArc : Fin 4 → ℝ) (i : Fin 4) (w₁ w₂ unionWidth : ℝ)
    (hwidth : unionWidth ≤ 37566/100000)
    (hunion : unionWidth ≤ w₁+w₂)
    (houtside : 1-unionWidth-4*(9974/100000 : ℝ) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin 4)) \ {i}, guardArc k)
    (hturn : 2*Real.pi ≤ |∑ k : Fin 4, increment k|)
    (hQ₁ : |increment i| < 2*Real.pi*(865/1000-3*w₁))
    (hQ₂ : |increment i| < 2*Real.pi*(865/1000-3*w₂))
    (hF : ∀ k ∉ ({i} : Finset (Fin 4)),
      |increment k| < 2*Real.pi*(361/1000-(12/7)*guardArc k)) : False := by
  classical
  let inside : Finset (Fin 4) := {i}
  let outside := (Finset.univ : Finset (Fin 4)) \ inside
  have hnon : 0 ≤ Real.pi*(w₁+w₂-unionWidth) := mul_nonneg (le_of_lt Real.pi_pos) (by linarith)
  have hblock : |∑ k ∈ inside, increment k| ≤
      2*Real.pi*(865/1000-(3/2:ℝ)*unionWidth) := by
    simp [inside]
    nlinarith
  have hex : ∃ k : Fin 4, k ∉ inside := by
    obtain ⟨k,hk⟩ := pair_outside_nonempty i i
    exact ⟨k,by simpa [inside] using hk⟩
  have hp := winding_block_strict_price increment
    (fun k => 361/1000-(12/7)*guardArc k) inside
    (865/1000-(3/2:ℝ)*unionWidth) hex hturn hblock hF
  have hcount : outside.card = 3 := by
    dsimp [outside,inside]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hsum : (∑ k ∈ outside, ((361/1000 : ℝ)-(12/7)*guardArc k)) =
      3*(361/1000 : ℝ)-(12/7)*(∑ k ∈ outside, guardArc k) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [hcount]
  change 1 < _ + ∑ k ∈ outside, ((361/1000 : ℝ)-(12/7)*guardArc k) at hp
  rw [hsum] at hp
  change 1-unionWidth-4*(9974/100000 : ℝ) ≤ ∑ k ∈ outside, guardArc k at houtside
  nlinarith

/-- Shared endpoint but different guards: a fixed convex combination of
Q and F cancels both the guard arcs and the two ear widths. -/
theorem four_core_distinct_guard_shared_end_two_ear_contradiction
    (increment guardArc : Fin 4 → ℝ) (i j : Fin 4) (hij : i ≠ j) (w₁ w₂ : ℝ)
    (houtside : 1-6*(9974/100000 : ℝ)-
      (1/2)*(guardArc i+guardArc j+w₁+w₂) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin 4)) \ {i,j}, guardArc k)
    (hturn : 2*Real.pi ≤ |∑ k : Fin 4, increment k|)
    (hQ₁ : |increment i| < 2*Real.pi*(865/1000-3*w₁))
    (hQ₂ : |increment j| < 2*Real.pi*(865/1000-3*w₂))
    (hF₁ : |increment i| < 2*Real.pi*(328/1000-(6/5)*guardArc i))
    (hF₂ : |increment j| < 2*Real.pi*(328/1000-(6/5)*guardArc j))
    (hF : ∀ k ∉ ({i,j} : Finset (Fin 4)),
      |increment k| < 2*Real.pi*(361/1000-(12/7)*guardArc k)) : False := by
  classical
  let inside : Finset (Fin 4) := {i,j}
  let outside := (Finset.univ : Finset (Fin 4)) \ inside
  let blockPrice : ℝ := 2*((5/7)*(328/1000)+(2/7)*(865/1000)) -
    (6/7)*(guardArc i+guardArc j+w₁+w₂)
  have hblock : |∑ k ∈ inside, increment k| ≤ 2*Real.pi*blockPrice := by
    have htri := abs_add_le (increment i) (increment j)
    simp only [inside,Finset.sum_insert,Finset.mem_singleton,Finset.sum_singleton,hij,not_false_eq_true]
    dsimp [blockPrice]
    nlinarith
  have hp := winding_block_strict_price increment
    (fun k => 361/1000-(12/7)*guardArc k) inside blockPrice
    (pair_outside_nonempty i j) hturn hblock hF
  have hcount : outside.card = 2 := pair_outside_card i j hij
  have hsum : (∑ k ∈ outside, ((361/1000 : ℝ)-(12/7)*guardArc k)) =
      2*(361/1000 : ℝ)-(12/7)*(∑ k ∈ outside, guardArc k) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [hcount]
  change 1 < blockPrice + ∑ k ∈ outside, ((361/1000 : ℝ)-(12/7)*guardArc k) at hp
  rw [hsum] at hp
  change 1-6*(9974/100000 : ℝ)-(1/2)*(guardArc i+guardArc j+w₁+w₂) ≤
    ∑ k ∈ outside, guardArc k at houtside
  dsimp [blockPrice] at hp
  nlinarith

end
end DiskCovering.N16.Lower.Classification
