module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanPathActual

@[expose] public section

/-! The checked four/six-rod fan edges imply actual boundary-angle bounds. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- A checked rod-path edge yields its signed difference inequality once its
model anchors and nodes are identified with the same actual `TwoCoreInput`.
The generic lift records the actual cyclic anchor ordering and arc budget. -/
theorem fanEdge_actual_angle_bound (ρ : ℝ) (z : ℕ → Point) (hr0 : 0 ≤ ρ)
    (hrUpper : ρ ≤ (Input.forceUpper : ℝ))
    (B : ℕ) (faces : List Face) (e : FanEdge) (T : Point → Point) (u : ℕ → ℝ)
    (hkind : e.kind = 2) (hcheck : fanEdgeCheck B faces e = true)
    (hrods : ∀ e ∈ auxiliary B faces, length (vsub (z e.2) (z e.1)) ≤ ρ)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i < B, T (z i) = boundaryPoint (u i))
    (hu0 : ∀ i < B, 0 ≤ u i)
    (hu1 : ∀ i < B, u i ≤ 1)
    (horder : ∀ i j, i < B → j < B → i ≤ j → u i ≤ u j)
    (hforward : ∀ i j, i < B → j < B →
      u j-u i+(if j < i then 1 else 0) ≤
        (((j+B-i)%B : ℕ) : ℝ)*(9974/100000)) :
    100000*u e.target-100000*u e.source ≤ (e.weight : ℝ) := by
  have hs := hcheck
  simp [fanEdgeCheck, hkind, List.all_eq_true] at hs
  have hsrc : e.source < B := by tauto
  have htgt : e.target < B := by tauto
  have hcaps : e.cap = 21143 ∨ e.cap = 37566 := by tauto
  have hn : ((e.target+B-e.source)%B)*9974 <
      100000-e.cap := by tauto
  have hw : e.weight = (e.cap : ℤ) - if e.target < e.source then 100000 else 0 := by tauto
  let shift : ℝ := if e.target < e.source then 1 else 0
  let δ := u e.target-u e.source+shift
  have hδ0 : 0 ≤ δ := by
    dsimp [δ,shift]
    by_cases h : e.target < e.source
    · simp only [h, ite_true]
      linarith [hu0 e.target htgt, hu1 e.source hsrc]
    · simp only [h, ite_false]
      simpa using sub_nonneg.mpr (horder _ _ hsrc htgt (le_of_not_gt h))
  have hδ1 : δ ≤ 1 := by
    dsimp [δ,shift]
    by_cases h : e.target < e.source
    · simp only [h, ite_true]
      have hh := horder _ _ htgt hsrc (le_of_lt h)
      linarith
    · simp only [h, ite_false]
      linarith [hu0 e.source hsrc, hu1 e.target htgt]
  have hδforward : δ ≤
      (((e.target+B-e.source)%B : ℕ) : ℝ)*(9974/100000) := by
    simpa [δ,shift] using hforward e.source e.target hsrc htgt
  have hnodes := fanEdge_actual_endpoint_length ρ z hr0 B faces e hkind hcheck hrods
  have hnodesT : length (vsub (T (z e.target))
      (T (z e.source))) ≤
        (if e.cap == 21143 then (4 : ℝ) else 6)*ρ := by
    rw [hisometry]
    exact hnodes
  rw [hanchor e.source hsrc, hanchor e.target htgt] at hnodesT
  have hperiod : boundaryPoint (u e.target+shift) = boundaryPoint (u e.target) := by
    dsimp [shift]
    by_cases h : e.target < e.source
    · simp [h, boundaryPoint_period_one]
    · simp [h]
  have hchord : length (vsub (boundaryPoint (u e.source))
      (boundaryPoint (u e.target+shift))) ≤
        (if e.cap == 21143 then (4 : ℝ) else 6)*ρ := by
    rw [hperiod, length_vsub_swap]
    exact hnodesT
  have hgap : (u e.target+shift)-u e.source = δ := by dsimp [δ]; ring
  have hgap0 : 0 ≤ (u e.target+shift)-u e.source := by rw [hgap]; exact hδ0
  have hgap1 : (u e.target+shift)-u e.source ≤ 1 := by rw [hgap]; exact hδ1
  rcases hcaps with hcap | hcap
  · have hn' := hn
    rw [hcap] at hn'
    norm_num at hn'
    have hnR : ((((e.target+B-e.source)%B)*9974 : ℕ) : ℝ) < 78857 := by
      exact_mod_cast hn'
    push_cast at hnR
    have hbranch : (u e.target+shift)-u e.source < 1-21143/100000 := by
      rw [hgap]
      nlinarith
    have hrod : length (vsub (boundaryPoint (u e.source))
        (boundaryPoint (u e.target+shift))) ≤ 4*ρ := by simpa [hcap] using hchord
    have hshort := fourRod_shortArc ρ (u e.source) (u e.target+shift)
      hr0 hrUpper hgap0 hgap1 hbranch hrod
    rw [hgap] at hshort
    by_cases hwrap : e.target < e.source
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 21143-100000 := by exact_mod_cast hw
      dsimp [δ,shift] at hshort
      simp [hwrap] at hshort
      nlinarith
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 21143 := by exact_mod_cast hw
      dsimp [δ,shift] at hshort
      simp [hwrap] at hshort
      nlinarith
  · have hn' := hn
    rw [hcap] at hn'
    norm_num at hn'
    have hnR : ((((e.target+B-e.source)%B)*9974 : ℕ) : ℝ) < 62434 := by
      exact_mod_cast hn'
    push_cast at hnR
    have hbranch : (u e.target+shift)-u e.source < 1-37566/100000 := by
      rw [hgap]
      nlinarith
    have hrod : length (vsub (boundaryPoint (u e.source))
        (boundaryPoint (u e.target+shift))) ≤ 6*ρ := by simpa [hcap] using hchord
    have hshort := sixRod_shortArc ρ (u e.source) (u e.target+shift)
      hr0 hrUpper hgap0 hgap1 hbranch hrod
    rw [hgap] at hshort
    by_cases hwrap : e.target < e.source
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 37566-100000 := by exact_mod_cast hw
      dsimp [δ,shift] at hshort
      simp [hwrap] at hshort
      nlinarith
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 37566 := by exact_mod_cast hw
      dsimp [δ,shift] at hshort
      simp [hwrap] at hshort
      nlinarith

end
end DiskCovering.N16.Lower.Classification
