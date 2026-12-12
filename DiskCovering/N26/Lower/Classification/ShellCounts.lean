module

public import DiskCovering.N26.Lower.Classification.SupportTangents
public import DiskCovering.N26.Lower.Minimality.SupportCircle
public import DiskCovering.Geometry.CentralPatch.CentralBarrier
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
meta import DiskCovering.N26.Lower.Classification.SupportTangents
meta import DiskCovering.N26.Lower.Minimality.SupportCircle
meta import DiskCovering.Geometry.CentralPatch.CentralBarrier
meta import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Classification.SupportTangents
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n workingUpper)
  (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

/-- A vertex on the positively winding original III boundary is a shell site,
    since the opposite original face contains a genuine boundary owner. -/
theorem cycle_shell (i : Fin C.cycle.length) : C.cycle.vertex i ∈ shellSites D.center := by
  let S := C.support i
  let z := C.cycle.vertex i
  let o := D.boundary.owner S.owner
  have hz : z ∉ unitBoundaryCells D.center := C.vertex_is_interior i
  have ho : o ∈ unitBoundaryCells D.center := (D.boundary.owner_range o).2 ⟨_,rfl⟩
  have hzmem : z ∈ S.outside.val := by rw [S.outside_eq]; simp [z]
  have hom : o ∈ S.outside.val := by rw [S.outside_eq]; simp [o]
  exact Finset.mem_filter.mpr ⟨mem_interiorSites.mpr hz,o,ho,by
    refine ⟨?_, S.outside.witness,
      S.outside.witness_mem D.normalizedCover.no_three_collinear _ hzmem,
      S.outside.witness_mem D.normalizedCover.no_three_collinear _ hom⟩
    intro he
    apply hz
    change C.cycle.vertex i ∈ unitBoundaryCells D.center
    rw [he]
    exact ho⟩

theorem cycle_plus_one_le_interior : C.cycle.length + 1 ≤ D.interiorSites.card := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  obtain ⟨z,hz,_⟩ := deep_contains_origin (L := (1/2 : ℝ)) D.covering
    (D.rho_lt.trans (by norm_num [workingUpper])) (by norm_num) (by norm_num)
    (by have hh := D.rho_lt; dsimp [workingUpper] at hh; linarith)
  have hd : 0 < (deepSites D.center).card := Finset.card_pos.mpr ⟨z,hz⟩
  have hi : Finset.univ.image C.cycle.vertex ⊆ shellSites D.center := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact cycle_shell D C i
  have count := Finset.card_le_card hi
  rw [Finset.card_image_of_injective _ C.cycle.vertex_injective] at count
  simp only [Finset.card_univ,Fintype.card_fin] at count
  have hsum : (shellSites D.center).card+(deepSites D.center).card=D.interiorSites.card :=
    shell_card_add_deep_card D.center
  omega

variable {D} in
def repeatedOwners := (usedOwners C).filter fun o => ¬ soleSupport C o

variable {D} in
theorem repeat_budget :
    (usedOwners C).card+(repeatedOwners C).card ≤ C.cycle.length := by
  let label := fun i : Fin C.cycle.length => (C.support i).owner
  let fiber := fun o : Fin D.B => Finset.univ.filter fun i => label i = o
  have part : C.cycle.length = ∑ o ∈ usedOwners C, (fiber o).card := by
    have hh := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin C.cycle.length)))
      (t := usedOwners C) (f := label) (fun i hi => Finset.mem_image_of_mem _ hi)
    simpa [fiber] using hh
  have each (o : Fin D.B) (ho : o ∈ usedOwners C) :
      1+(if ¬ soleSupport C o then 1 else 0) ≤ (fiber o).card := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ho
    have hp : 0 < (fiber o).card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨by simp,ha⟩⟩
    by_cases sole : soleSupport C o
    · rw [ite_eq_right (not_not_intro sole)]
      omega
    · rw [ite_eq_left sole]
      by_contra! h
      apply sole
      intro b d hbo hdo
      have hu := Finset.card_le_one.mp (show (fiber o).card ≤ 1 by omega)
      exact hu b (Finset.mem_filter.mpr ⟨by simp,hbo⟩) d (Finset.mem_filter.mpr ⟨by simp,hdo⟩)
  rw [part]
  have hf : (∑ o ∈ usedOwners C, if ¬ soleSupport C o then (1 : ℕ) else 0) =
      (repeatedOwners C).card := by
    rw [← Finset.sum_filter]
    simp [repeatedOwners]
  have hh := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,hf] at hh
  simpa using hh

def priceBudget (b K v : ℕ) (i : Fin 8) : ℚ :=
  ((K:ℚ)-v)*(linesF i).intercept + v*(linesG i).intercept -
    (linesF i).price * max 0 (1-((b:ℚ)-K)*arcCap)

theorem priced_cycle (i : Fin 8) :
    1 ≤ priceBudget D.B (usedOwners C).card (repeatedOwners C).card i := by
  let S := usedOwners C
  let V := repeatedOwners C
  let a := fun o : Fin D.B => (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) o
  let p : ℝ := (linesF i).price
  let f : ℝ := (linesF i).intercept
  let g : ℝ := (linesG i).intercept
  have ha (o : Fin D.B) := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
    (Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le) o
  have row (o : Fin D.B) :
      (if soleSupport C o then Energy.SupportCapacity.F workingUpper (a o)
       else Energy.SupportCapacity.G workingUpper (a o)) ≤
      (f + (if ¬ soleSupport C o then g-f else 0)) - p*a o := by
    have hh := physical_lines i (ha o)
    rw [← prices_equal i] at hh
    by_cases h : soleSupport C o
    · simpa [h,f,p,a] using hh.1
    · simpa [h,f,g,p,a] using hh.2
  have hb := actual_grouped_support_capacity D C
  rw [Finset.sum_coe_sort S (fun o : Fin D.B =>
    if soleSupport C o then Energy.SupportCapacity.F workingUpper (a o)
    else Energy.SupportCapacity.G workingUpper (a o))] at hb
  have bound := (le_trans hb (Finset.sum_le_sum (s := S) (fun o _ => row o)))
  have hpq : 0 ≤ (linesF i).price := by fin_cases i <;> decide +kernel
  have hprice : 0 ≤ p := Rat.cast_nonneg.mpr hpq
  have hcap := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary S (A := (arcCap:ℝ)))
    (fun o _ => (ha o).2.trans max_arc_le)
  have hpos : 0 ≤ ∑ o ∈ S, a o := Finset.sum_nonneg (fun o _ => ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos D.boundary) o).le)
  have hlow := mul_le_mul_of_nonneg_left (max_le hpos hcap) hprice
  have hsplit : (∑ o ∈ S, if ¬ soleSupport C o then g-f else 0) = (V.card:ℝ)*(g-f) := by
    rw [← Finset.sum_filter]
    simp [V,S,repeatedOwners]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsplit, ← Finset.mul_sum] at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  change (1:ℚ) ≤ _
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast [priceBudget]
  dsimp [f,g,p,S,V,a] at *
  nlinarith only [bound,hlow]

def supported (b k K v : ℕ) : Bool :=
  decide (v ≤ K ∧ K+v ≤ k) && (List.finRange 8).all (fun i => decide (1 ≤ priceBudget b K v i))

theorem actual_supported : supported D.B C.cycle.length (usedOwners C).card (repeatedOwners C).card = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ⟨Finset.card_le_card (Finset.filter_subset _ _),repeat_budget C⟩,
    List.all_eq_true.mpr (fun i _ => decide_eq_true (priced_cycle D C i))⟩

theorem actual_supported_at {b : ℕ} (hb : D.B = b) :
    supported b C.cycle.length (usedOwners C).card (repeatedOwners C).card = true :=
  (congrArg (fun t => supported t C.cycle.length (usedOwners C).card (repeatedOwners C).card) hb).symm.trans
    (actual_supported D C)

attribute [-instance] Classical.propDecidable in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 100000 in
private theorem finite_support_cases (k K v : Fin 12) :
    (k.val ≤ 11 → supported 14 k K v = true → 9 ≤ k.val) ∧
    (k.val ≤ 10 → supported 15 k K v = true → 8 ≤ k.val) ∧
    (k.val ≤ 9 → supported 16 k K v = true → 8 ≤ k.val) ∧
    (k.val ≤ 8 → supported 17 k K v = true →
      k.val=8 ∧ ((K.val=7 ∧ v.val=1) ∨ (K.val=8 ∧ v.val=0))) := by
  revert k K v
  native_decide

/-- The two B17 support multiplicities come from the real winding cycle,
    its original faces and one shared price for sparse and repeated support. -/
theorem shell_cases {D : RadialStrictVoronoiCover 26 workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hm : D.m=26) :
    (D.B=14 → 9 ≤ C.cycle.length ∧ C.cycle.length ≤ 11) ∧
    (D.B=15 → 8 ≤ C.cycle.length ∧ C.cycle.length ≤ 10) ∧
    (D.B=16 → 8 ≤ C.cycle.length ∧ C.cycle.length ≤ 9) ∧
    (D.B=17 → C.cycle.length=8 ∧
      (((usedOwners C).card=7 ∧ (repeatedOwners C).card=1) ∨
       ((usedOwners C).card=8 ∧ (repeatedOwners C).card=0))) := by
  have hcycle := cycle_plus_one_le_interior D C
  have sites := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have rep := repeat_budget C
  have hsub : (repeatedOwners C).card ≤ (usedOwners C).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases bh : 14 ≤ D.B
  · have hk : C.cycle.length < 12 := by omega
    have hK : (usedOwners C).card < 12 := by omega
    have hv : (repeatedOwners C).card < 12 := by omega
    have H := finite_support_cases ⟨_,hk⟩ ⟨_,hK⟩ ⟨_,hv⟩
    constructor
    · intro h
      have upper : C.cycle.length ≤ 11 := by omega
      exact ⟨H.1 upper (actual_supported_at D C h), upper⟩
    constructor
    · intro h
      have upper : C.cycle.length ≤ 10 := by omega
      exact ⟨H.2.1 upper (actual_supported_at D C h), upper⟩
    constructor
    · intro h
      have upper : C.cycle.length ≤ 9 := by omega
      exact ⟨H.2.2.1 upper (actual_supported_at D C h), upper⟩
    · intro h
      have upper : C.cycle.length ≤ 8 := by omega
      exact H.2.2.2 upper (actual_supported_at D C h)
  · omega

theorem cycle_eight_of_B15_or_B16 {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hm : D.m ≤ 25) (hb : D.B=15 ∨ D.B=16) :
    8 ≤ C.cycle.length := by
  have hsize := cycle_plus_one_le_interior D C
  have hparts := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have rep := repeat_budget C
  have hvK : (repeatedOwners C).card ≤ (usedOwners C).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hk : C.cycle.length < 12 := by omega
  have hK : (usedOwners C).card < 12 := by omega
  have hv : (repeatedOwners C).card < 12 := by omega
  have hcases := finite_support_cases ⟨_,hk⟩ ⟨_,hK⟩ ⟨_,hv⟩
  rcases hb with hb | hb
  · have upper : C.cycle.length ≤ 10 := by omega
    exact hcases.2.1 upper (actual_supported_at D C hb)
  · have upper : C.cycle.length ≤ 9 := by omega
    exact hcases.2.2.1 upper (actual_supported_at D C hb)

end
end DiskCovering.N26.Lower.Classification
