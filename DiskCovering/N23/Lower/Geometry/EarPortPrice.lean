module

public import DiskCovering.N23.Lower.Geometry.EarMixedPrice

@[expose] public section

/-! Finite endpoint bookkeeping. A fixed-point-free involution pairs the
two real face incidences at each spoke. Normal faces have one physical
arc, shared by their two ports; patch faces retain their two different
terminal arcs. The theorem charges every arc once and pays the proved
discount for every normal-to-patch incidence.
-/
namespace DiskCovering.N23.Lower.Geometry.EarPortPrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarMixedPrice
open scoped BigOperators Classical
noncomputable section

variable {F : Type*} [Fintype F]
variable (mate : (F × Fin 2) ≃ (F × Fin 2))
variable (hinv : Function.Involutive mate)
variable (normal : F → Prop) [DecidablePred normal]
variable (arc : F × Fin 2 → ℝ)

def mixed : Finset (F × Fin 2) :=
  Finset.univ.filter fun p => normal p.1 ∧ ¬ normal (mate p).1

def pairValue (p : F × Fin 2) : ℝ := DiskCovering.N23.Lower.Geometry.EarMixedPrice.J (max (arc p) (arc (mate p)))/2

omit [Fintype F] in
include hinv in
theorem pairValue_mate (p : F × Fin 2) :
    pairValue mate arc (mate p) = pairValue mate arc p := by
  simp only [pairValue,hinv p,max_comm]

theorem sum_mate (w : F × Fin 2 → ℝ) : (∑ p, w (mate p)) = ∑ p, w p :=
  Equiv.sum_comp mate w

section
include hinv

theorem mixed_value_reindex :
    (∑ p : F × Fin 2, if normal p.1 ∧ ¬ normal (mate p).1 then pairValue mate arc p else 0) =
    ∑ p : F × Fin 2, if ¬ normal p.1 ∧ normal (mate p).1 then pairValue mate arc p else 0 := by
  rw [← sum_mate mate (fun p => if normal p.1 ∧ ¬ normal (mate p).1 then pairValue mate arc p else 0)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [hinv p,pairValue_mate mate hinv arc p,and_comm]

theorem mixed_cost_reindex :
    (∑ p : F × Fin 2, if normal p.1 ∧ ¬ normal (mate p).1 then line (arc (mate p)) else 0) =
    ∑ p : F × Fin 2, if ¬ normal p.1 ∧ normal (mate p).1 then line (arc p) else 0 := by
  rw [← sum_mate mate (fun p =>
    if normal p.1 ∧ ¬ normal (mate p).1 then line (arc (mate p)) else 0)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [hinv p,and_comm]

theorem patch_patch_cost_reindex :
    (∑ p : F × Fin 2, if ¬ normal p.1 ∧ ¬ normal (mate p).1 then line (arc (mate p)) else 0) =
    ∑ p : F × Fin 2, if ¬ normal p.1 ∧ ¬ normal (mate p).1 then line (arc p) else 0 := by
  rw [← sum_mate mate (fun p =>
    if ¬ normal p.1 ∧ ¬ normal (mate p).1 then line (arc (mate p)) else 0)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [hinv p,and_comm]

end

theorem mixed_count :
    (∑ f : F, if normal f then
      ((Finset.univ.filter fun j : Fin 2 => ¬ normal (mate (f,j)).1).card : ℝ) else 0) =
      ((mixed mate normal).card : ℝ) := by
  simp only [mixed,Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : normal f <;> simp [hf]

section
include hinv

/-- The whole mixed star inequality, with actual arc occurrences. All
geometry is kept in `arc`; the only transport hypothesis identifies the
two occurrences of a normal face's one real support owner. -/
theorem budget (ha : ∀ p, arc p ∈ physicalDomain U)
    (hn : ∀ f, normal f → ∀ j : Fin 2, arc (f,j) = arc (f,0)) :
    (∑ f : F, if normal f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (arc (f,0)) else
      ∑ j : Fin 2, pairValue mate arc (f,j)) ≤
    (∑ f : F, if normal f then line (arc (f,0)) else
      ∑ j : Fin 2, line (arc (f,j))) -
      ((mixed mate normal).card : ℝ)*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.discount : ℝ) := by
  let ne : ℝ := ∑ f : F, if normal f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (arc (f,0)) else 0
  let nc : ℝ := ∑ f : F, if normal f then line (arc (f,0)) else 0
  let nj : ℝ := ∑ p : F × Fin 2,
    if normal p.1 ∧ ¬ normal (mate p).1 then pairValue mate arc p else 0
  let pc : ℝ := ∑ p : F × Fin 2,
    if ¬ normal p.1 ∧ normal (mate p).1 then line (arc p) else 0
  let pj : ℝ := ∑ p : F × Fin 2,
    if ¬ normal p.1 ∧ ¬ normal (mate p).1 then pairValue mate arc p else 0
  let qc : ℝ := ∑ p : F × Fin 2,
    if ¬ normal p.1 ∧ ¬ normal (mate p).1 then line (arc p) else 0
  have group (f : F) :
      (if normal f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (arc (f,0)) + ∑ j : Fin 2,
        if ¬ normal (mate (f,j)).1 then pairValue mate arc (f,j) else 0 else 0) ≤
      (if normal f then line (arc (f,0)) + ∑ j : Fin 2,
        if ¬ normal (mate (f,j)).1 then line (arc (mate (f,j))) else 0 else 0) -
      (if normal f then
        ((Finset.univ.filter fun j : Fin 2 => ¬ normal (mate (f,j)).1).card : ℝ) else 0)*
        (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.discount : ℝ) := by
    by_cases hf : normal f
    · simp only [ite_eq_left hf]
      have h := normal_ends (ha (f,0)) (fun j => arc (mate (f,j)))
        (fun j => ha _) (Finset.univ.filter fun j => ¬ normal (mate (f,j)).1)
      simpa only [Finset.sum_filter,pairValue,hn f hf] using h
    · simp only [ite_eq_right hf,zero_mul,sub_zero,le_refl]
  have hg := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset F)) => group f)
  have hleft : (∑ f : F, if normal f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (arc (f,0)) + ∑ j : Fin 2,
      if ¬ normal (mate (f,j)).1 then pairValue mate arc (f,j) else 0 else 0) = ne+nj := by
    dsimp only [ne,nj]
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : normal f <;> simp [hf]
  have hright : (∑ f : F, if normal f then line (arc (f,0)) + ∑ j : Fin 2,
      if ¬ normal (mate (f,j)).1 then line (arc (mate (f,j))) else 0 else 0) = nc+pc := by
    dsimp only [nc,pc]
    rw [← mixed_cost_reindex mate hinv normal arc,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : normal f <;> simp [hf]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul] at hg
  rw [hleft,hright,mixed_count mate normal] at hg
  have hpp : pj ≤ qc := by
    have hh : pj ≤ (qc + ∑ p : F × Fin 2,
        if ¬ normal p.1 ∧ ¬ normal (mate p).1 then line (arc (mate p)) else 0)/2 := by
      dsimp only [pj,qc]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : ¬ normal p.1 ∧ ¬ normal (mate p).1
      · simp only [ite_eq_left hp,pairValue]
        exact div_le_div_of_nonneg_right (patch_pair (ha p) (ha (mate p))) (by norm_num)
      · simp only [ite_eq_right hp,zero_add,zero_div,le_refl]
    rw [patch_patch_cost_reindex mate hinv normal arc] at hh
    change pj ≤ (qc+qc)/2 at hh
    linarith only [hh]
  have hvalue : (∑ f : F, if normal f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (arc (f,0)) else
      ∑ j : Fin 2, pairValue mate arc (f,j)) = ne+nj+pj := by
    dsimp only [ne,nj,pj]
    rw [mixed_value_reindex mate hinv normal arc,Fintype.sum_prod_type,
      Fintype.sum_prod_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : normal f
    · simp [hf]
    · simp only [hf,not_false_eq_true,ite_false,true_and,zero_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : normal (mate (f,j)).1 <;> simp [hj]
  have hcost : (∑ f : F, if normal f then line (arc (f,0)) else
      ∑ j : Fin 2, line (arc (f,j))) = nc+pc+qc := by
    dsimp only [nc,pc,qc]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : normal f
    · simp [hf]
    · simp only [hf,not_false_eq_true,ite_false,true_and,zero_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : normal (mate (f,j)).1 <;> simp [hj]
  rw [hvalue,hcost]
  linarith only [hg,hpp]

/-- Signed flux across the two color classes vanishes. This uses the
two actual ports at each face; it does not assume a cyclic word. -/
theorem signed_mixed_zero (sgn : F × Fin 2 → ℝ)
    (hface : ∀ f, (∑ j : Fin 2, sgn (f,j)) = 0)
    (hflip : ∀ p, sgn (mate p) = -sgn p) :
    (∑ p ∈ mixed mate normal, sgn p) = 0 := by
  let nn : ℝ := ∑ p : F × Fin 2,
    if normal p.1 ∧ normal (mate p).1 then sgn p else 0
  have hnn : nn = 0 := by
    have he : nn = -nn := by
      dsimp only [nn]
      nth_rw 1 [← sum_mate mate (fun p =>
        if normal p.1 ∧ normal (mate p).1 then sgn p else 0)]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [hinv p,hflip p]
      by_cases hf : normal p.1 <;> by_cases hg : normal (mate p).1 <;> simp [hf,hg]
    linarith only [he]
  have hall : (∑ p : F × Fin 2, if normal p.1 then sgn p else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro f _
    by_cases hf : normal f <;> simp [hf,hface f]
  have hsplit : (∑ p : F × Fin 2, if normal p.1 then sgn p else 0) =
      nn + ∑ p ∈ mixed mate normal, sgn p := by
    dsimp only [nn,mixed]
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hf : normal p.1 <;> by_cases hg : normal (mate p).1 <;> simp [hf,hg]
  rw [hsplit,hnn,zero_add] at hall
  exact hall

theorem two_le_mixed (sgn : F × Fin 2 → ℝ)
    (hface : ∀ f, (∑ j : Fin 2, sgn (f,j)) = 0)
    (hflip : ∀ p, sgn (mate p) = -sgn p)
    (hne : ∀ p, sgn p ≠ 0) (hm : (mixed mate normal).Nonempty) :
    2 ≤ (mixed mate normal).card := by
  have hp := Finset.card_pos.mpr hm
  by_contra hh
  have hone : (mixed mate normal).card = 1 := by omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
  have hz := signed_mixed_zero mate hinv normal sgn hface hflip
  rw [hp,Finset.sum_singleton] at hz
  exact hne p hz

end

end
end DiskCovering.N23.Lower.Geometry.EarPortPrice
