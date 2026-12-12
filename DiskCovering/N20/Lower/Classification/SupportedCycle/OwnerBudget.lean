module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualCycle

@[expose] public section

/-!
The capacity ledger is proved for the actual cycle constructed from an
arbitrary cover.  A boundary owner with one supported edge contributes F;
all edges with a repeated physical owner contribute one G.  The complete
circle cover and the multiplicity identity are both proved here, so no
capacity-budget premise is supplied by the caller.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.CapacityPoints DiskCovering.N20.Lower.Classification.RepeatGap
open DiskCovering.N20.Lower.Classification.CapacityGeometry Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

def ownerWidth (b : Fin D.cycle.count) : ℝ :=
  if (E.fiber b).card=1 then F radiusUpper (responsibility D b)
  else G radiusUpper (responsibility D b)

theorem ownerWidth_nonneg (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    0 ≤ E.ownerWidth b := by
  classical
  unfold ownerWidth
  split_ifs
  · exact F_nonneg (responsibility_pos D b).le (responsibility_physical D hRU b)
  · exact G_nonneg (responsibility_pos D b).le (responsibility_physical D hRU b)

theorem ownerWidth_le_G (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    E.ownerWidth b ≤ G radiusUpper (responsibility D b) := by
  classical
  unfold ownerWidth
  split_ifs
  · exact F_le_G (responsibility_pos D b).le (responsibility_physical D hRU b)
  · exact le_rfl

theorem ownerWidth_lt_three_tenths (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    E.ownerWidth b < 3/10 :=
  (E.ownerWidth_le_G hRU b).trans_lt
    (G_lt_three_tenths (responsibility_pos D b).le (responsibility_physical D hRU b))

theorem ownerWidth_diameter (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count)
    {p q : Point} (hp : p ∈ E.ownerShadow b) (hq : q ∈ E.ownerShadow b) :
    angle p q ≤ 2*Real.pi*E.ownerWidth b := by
  classical
  unfold ownerWidth
  split_ifs with hsingle
  · exact E.single_owner_shadow_diameter hRU b hsingle hp hq
  · exact E.owner_shadow_diameter hRU b hp hq

/-- Every unit direction is charged to one of these same physical owners. -/
theorem merged_budget (hRU : R ≤ radiusUpper) :
    1 ≤ ∑ b ∈ E.usedOwners, E.ownerWidth b := by
  classical
  have h := DiskCovering.N20.Lower.Classification.SupportedCycle.ShadowBudget.budget
    (fun b : E.usedOwners => E.ownerShadow b.val)
    (fun b : E.usedOwners => E.ownerWidth b.val)
    (fun b => E.ownerWidth_nonneg hRU b.val)
    (fun b => (E.ownerWidth_lt_three_tenths hRU b.val).le)
    (E.owner_shadows_cover hRU)
    (fun b _ hp _ hq => E.ownerWidth_diameter hRU b.val hp hq)
  simpa only [Finset.sum_coe_sort] using h

/-- The fibers are the actual edge-to-owner map, so their cardinalities
sum to the cycle length exactly, including every repeated owner. -/
theorem fiber_sum : (∑ b ∈ E.usedOwners, (E.fiber b).card)=E.k := by
  classical
  calc
    (∑ b ∈ E.usedOwners, (E.fiber b).card) =
        ∑ b ∈ E.usedOwners, ∑ i : Fin E.k, if E.guard i=b then 1 else 0 := by
      simp only [fiber,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin E.k, ∑ b ∈ E.usedOwners, if E.guard i=b then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = E.k := by simp [eq_comm,E.guard_used]

theorem ownerWidth_le_repeat_charge (hRU : R ≤ radiusUpper)
    {b : Fin D.cycle.count} (hb : b ∈ E.usedOwners) :
    E.ownerWidth b ≤ F radiusUpper (responsibility D b)+
      (((E.fiber b).card : ℝ)-1)/15 := by
  classical
  have hpositive := E.fiber_positive hb
  by_cases hsingle : (E.fiber b).card=1
  · simp [ownerWidth,hsingle]
  · have htwo : 2 ≤ (E.fiber b).card := by omega
    have htwoR : (2 : ℝ) ≤ (E.fiber b).card := by exact_mod_cast htwo
    have hgap := (physical_repeat_gap radiusUpper_pos radiusUpper_lt_third
      (responsibility_pos D b).le (responsibility_physical D hRU b)).2
    change G radiusUpper (responsibility D b)-F radiusUpper (responsibility D b) < 1/15 at hgap
    rw [ownerWidth,ite_eq_right hsingle]
    linarith

theorem repeat_budget (hRU : R ≤ radiusUpper) :
    1 ≤ (∑ b ∈ E.usedOwners, F radiusUpper (responsibility D b))+
      ((E.k-E.usedOwners.card : ℕ) : ℝ)/15 := by
  classical
  have hfiber : (∑ b ∈ E.usedOwners, ((E.fiber b).card : ℝ))=(E.k : ℝ) := by
    exact_mod_cast E.fiber_sum
  have hcharge : (∑ b ∈ E.usedOwners, (((E.fiber b).card : ℝ)-1)/15) =
      ((E.k-E.usedOwners.card : ℕ) : ℝ)/15 := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,hfiber]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Nat.cast_sub E.used_le_k]
  calc
    1 ≤ ∑ b ∈ E.usedOwners, E.ownerWidth b := E.merged_budget hRU
    _ ≤ ∑ b ∈ E.usedOwners, (F radiusUpper (responsibility D b)+
        (((E.fiber b).card : ℝ)-1)/15) :=
      Finset.sum_le_sum (fun b hb => E.ownerWidth_le_repeat_charge hRU hb)
    _ = _ := by rw [Finset.sum_add_distrib,hcharge]

theorem uniform_G_budget (hRU : R ≤ radiusUpper) :
    1 ≤ (E.usedOwners.card : ℝ)*G radiusUpper 0 := by
  classical
  calc
    1 ≤ ∑ b ∈ E.usedOwners, E.ownerWidth b := E.merged_budget hRU
    _ ≤ ∑ _b ∈ E.usedOwners, G radiusUpper 0 := Finset.sum_le_sum (fun b _ =>
      (E.ownerWidth_le_G hRU b).trans
        (G_le_zero (responsibility_pos D b).le (responsibility_physical D hRU b)))
    _ = _ := by simp [nsmul_eq_mul]

/-- The five numerical alternatives now follow from the actual covering,
actual BII witnesses, actual boundary responsibilities, and actual shadows. -/
theorem shape (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.CapacityLedger.Shape D.cycle.count E.k E.usedOwners.card :=
  DiskCovering.N20.Lower.Classification.SupportLineActual.necessary_shape (responsibility D) E.usedOwners
    D.owners_lower D.owners_upper E.k_lower E.total_budget
    E.used_positive E.used_le_k
    (fun b => (responsibility_pos D b).le) (responsibility_physical D hRU)
    (responsibility_sum D) (fun _ => E.uniform_G_budget hRU) (E.repeat_budget hRU)

theorem guard_injective_of_all_distinct (hK : E.usedOwners.card=E.k) :
    Function.Injective E.guard := by
  classical
  have hcard : (Finset.univ.image E.guard).card=(Finset.univ : Finset (Fin E.k)).card := by
    simpa only [usedOwners,Finset.card_univ,Fintype.card_fin] using hK
  have h := Finset.card_image_iff.mp hcard
  intro i j hij
  exact h (Finset.mem_univ i) (Finset.mem_univ j) hij

theorem responsibility_sum_of_all_distinct (hRU : R ≤ radiusUpper)
    (hK : E.usedOwners.card=E.k) :
    1-((D.cycle.count-E.k : ℕ) : ℝ)*arcUpper ≤
      ∑ i, responsibility D (E.guard i) := by
  classical
  have h := DiskCovering.N20.Lower.Classification.AffineBudget.selected_responsibility (responsibility D) E.usedOwners
    (fun b => DiskCovering.N20.Lower.Classification.SupportLineActual.physical_le_arcUpper (responsibility_physical D hRU b))
    (responsibility_sum D)
  rw [hK] at h
  have hsum : (∑ b ∈ E.usedOwners, responsibility D b)=
      ∑ i, responsibility D (E.guard i) := by
    unfold usedOwners
    rw [Finset.sum_image (E.guard_injective_of_all_distinct hK).injOn]
  rwa [hsum] at h

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
