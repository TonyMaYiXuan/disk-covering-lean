module

public import DiskCovering.N23.Lower.Geometry.EarPortPrice

@[expose] public section

/-! Finite paired-incidence bookkeeping when every patch port meets a
normal face. The scalar group price can depend on the number of patch
faces, and its transition term may have either sign. -/
namespace DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice
open scoped BigOperators Classical
noncomputable section

variable {F : Type*} [Fintype F] [DecidableEq F]
variable (mate : (F × Fin 2) ≃ (F × Fin 2)) (hinv : Function.Involutive mate)
variable (normal : F → Prop) [DecidablePred normal]
include hinv
theorem mixed_card (hnop : ∀ p : F × Fin 2, ¬normal p.1 → normal (mate p).1) :
    (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed mate normal).card = 2*Fintype.card {f : F // ¬normal f} := by
  have he : (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed mate normal).image mate =
      Finset.univ.filter (fun p : F × Fin 2 => ¬normal p.1) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.2⟩
    · intro hp
      have hn := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨mate p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnop p hn,by simpa only [hinv p] using hn⟩,
        hinv p⟩
  have hh : (Finset.univ.filter (fun p : F × Fin 2 => ¬normal p.1)) =
      (Finset.univ.filter (fun f : F => ¬normal f)) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext p
    simp
  have hc := Finset.card_image_of_injective (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed mate normal) mate.injective
  rw [he,hh,Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  have hn : (Finset.univ.filter (fun f : F => ¬normal f)).card =
      Fintype.card {f : F // ¬normal f} := by simp only [Fintype.card_subtype]
  rw [hn] at hc
  omega

/-- `value` is the symmetric half-capacity of one actual patch port.
Every normal group uses its own physical arc and precisely the arcs of
its adjacent patch ports. The hypothesis is the checked scalar group
inequality, not a premise about the global covering. -/
theorem budget (value : F × Fin 2 → ℝ) (normalValue normalCost : F → ℝ)
    (portCost : F × Fin 2 → ℝ) (δ : ℝ)
    (hsym : ∀ p, value (mate p) = value p)
    (hnop : ∀ p, ¬normal p.1 → normal (mate p).1)
    (hgroup : ∀ f, normal f →
      normalValue f+(∑ j : Fin 2, if ¬normal (mate (f,j)).1 then value (f,j) else 0) ≤
      normalCost f+(∑ j : Fin 2, if ¬normal (mate (f,j)).1 then portCost (mate (f,j)) else 0)-
      ((Finset.univ.filter (fun j : Fin 2 => ¬normal (mate (f,j)).1)).card : ℝ)*δ) :
    (∑ f : F, if normal f then normalValue f else ∑ j : Fin 2, value (f,j)) ≤
    (∑ f : F, if normal f then normalCost f else ∑ j : Fin 2, portCost (f,j))-
      2*(Fintype.card {f : F // ¬normal f} : ℝ)*δ := by
  have hvalue : (∑ p : F × Fin 2, if normal p.1 ∧ ¬normal (mate p).1 then value p else 0) =
      ∑ p : F × Fin 2, if ¬normal p.1 then value p else 0 := by
    rw [← DiskCovering.N23.Lower.Geometry.EarPortPrice.sum_mate mate (fun p =>
      if normal p.1 ∧ ¬normal (mate p).1 then value p else 0)]
    apply Finset.sum_congr rfl
    intro p _
    simp only [hinv p,hsym p]
    by_cases hn : normal p.1
    · simp [hn]
    · simp [hn,hnop p hn]
  have hcost : (∑ p : F × Fin 2,
      if normal p.1 ∧ ¬normal (mate p).1 then portCost (mate p) else 0) =
      ∑ p : F × Fin 2, if ¬normal p.1 then portCost p else 0 := by
    rw [← DiskCovering.N23.Lower.Geometry.EarPortPrice.sum_mate mate (fun p =>
      if normal p.1 ∧ ¬normal (mate p).1 then portCost (mate p) else 0)]
    apply Finset.sum_congr rfl
    intro p _
    simp only [hinv p]
    by_cases hn : normal p.1
    · simp [hn]
    · simp [hn,hnop p hn]
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset F)) =>
    show (if normal f then normalValue f+∑ j : Fin 2,
      if ¬normal (mate (f,j)).1 then value (f,j) else 0 else 0) ≤
      (if normal f then normalCost f+∑ j : Fin 2,
        if ¬normal (mate (f,j)).1 then portCost (mate (f,j)) else 0 else 0)-
      (if normal f then ((Finset.univ.filter (fun j : Fin 2 =>
        ¬normal (mate (f,j)).1)).card : ℝ) else 0)*δ from by
      by_cases hn : normal f
      · simpa only [ite_eq_left hn] using hgroup f hn
      · simp only [ite_eq_right hn,zero_mul,sub_zero,le_refl])
  have left_eq : (∑ f : F, if normal f then normalValue f+∑ j : Fin 2,
      if ¬normal (mate (f,j)).1 then value (f,j) else 0 else 0) =
      ∑ f : F, if normal f then normalValue f else ∑ j : Fin 2, value (f,j) := by
    calc
      _ = (∑ f : F, if normal f then normalValue f else 0)+
          ∑ p : F × Fin 2, if normal p.1 ∧ ¬normal (mate p).1 then value p else 0 := by
        rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hn : normal f <;> simp [hn]
      _ = _ := by
        rw [hvalue,Fintype.sum_prod_type,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hn : normal f <;> simp [hn]
  have right_eq : (∑ f : F, if normal f then normalCost f+∑ j : Fin 2,
      if ¬normal (mate (f,j)).1 then portCost (mate (f,j)) else 0 else 0) =
      ∑ f : F, if normal f then normalCost f else ∑ j : Fin 2, portCost (f,j) := by
    calc
      _ = (∑ f : F, if normal f then normalCost f else 0)+
          ∑ p : F × Fin 2, if normal p.1 ∧ ¬normal (mate p).1 then portCost (mate p) else 0 := by
        rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hn : normal f <;> simp [hn]
      _ = _ := by
        rw [hcost,Fintype.sum_prod_type,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hn : normal f <;> simp [hn]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul] at hsum
  rw [left_eq,right_eq,DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed_count mate normal,
    mixed_card mate hinv normal hnop] at hsum
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using hsum

end
end DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice
