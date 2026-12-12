module

public import DiskCovering.N16.Lower.Classification.TwoCoreArcBudget

@[expose] public section

/-! Arc accounting for an actual four-owner cap and the same four distinct
core guards. No geometric price is postulated by these identities. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem twoCore_four_cap_arc_lower (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (cap : Finset (Fin s.B)) (hcap : cap.card = 4) :
    1-8*(9974/100000 : ℝ) ≤ ∑ j ∈ cap, twoCoreArc ρ s j := by
  have h := twoCore_selected_arc_lower ρ s cap
  have hremaining : s.B-cap.card = 8 := by omega
  rw [hremaining] at h
  norm_num at h ⊢
  exact h

/-- The cap and the guards are actual owner indices. Their overlap is
counted through the same injective guard map used for the core faces. -/
theorem twoCore_four_cap_outside_guard_lower (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (cap : Finset (Fin s.B)) (hcap : cap.card = 4)
    (guard : Fin 4 → Fin s.B) (hinj : Function.Injective guard) :
    let inside := Finset.univ.filter (fun i : Fin 4 => guard i ∈ cap)
    1-(∑ j ∈ cap, twoCoreArc ρ s j)-
        (4+inside.card)*(9974/100000 : ℝ) ≤
      ∑ i ∈ Finset.univ \ inside, twoCoreArc ρ s (guard i) := by
  classical
  let guards := (Finset.univ : Finset (Fin 4)).image guard
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun i => guard i ∈ cap)
  let outside := (Finset.univ : Finset (Fin 4)).filter (fun i => guard i ∉ cap)
  have hinImage : inside.image guard = cap ∩ guards := by
    ext j
    simp only [inside,guards,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_inter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,⟨i,rfl⟩⟩
    · rintro ⟨hj, i, rfl⟩
      exact ⟨i,hj,rfl⟩
  have hinter : (cap ∩ guards).card = inside.card := by
    have h := Finset.card_image_of_injective inside hinj
    rw [hinImage] at h
    exact h
  have hguards : guards.card = 4 := by
    dsimp [guards]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hk : inside.card ≤ 4 := by
    have h := Finset.card_le_univ inside
    simpa using h
  have hunion : (cap ∪ guards).card = 8-inside.card := by
    have h := Finset.card_union_add_card_inter cap guards
    rw [hinter,hcap,hguards] at h
    omega
  have hremaining : s.B-(cap ∪ guards).card = 4+inside.card := by
    omega
  have houtsideEq : (Finset.univ : Finset (Fin 4)) \ inside = outside := by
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
  have hcast : ((4+inside.card : ℕ) : ℝ) = 4+(inside.card : ℝ) := by push_cast; ring
  rw [hcast] at h
  change 1-(∑ j ∈ cap, twoCoreArc ρ s j)-
      (4+inside.card)*(9974/100000 : ℝ) ≤
    ∑ i ∈ Finset.univ \ inside, twoCoreArc ρ s (guard i)
  rw [houtsideEq]
  linarith

end
end DiskCovering.N16.Lower.Classification
