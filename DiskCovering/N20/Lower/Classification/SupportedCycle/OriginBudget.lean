module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.OwnerBudget

@[expose] public section

/-!
The two short supported cycles cannot contain a centre whose disk covers
the origin.  The two actual incident BII faces share that centre, and their
J capacities are charged jointly at one common affine price.  Thus the
actual prepared covering has all twenty sites and one of the five required
(boundary, inner, cycle, distinct-guard) count patterns.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (blend length length_le_of_sq_le sqNorm)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.CapacityPoints DiskCovering.N20.Lower.Classification.RepeatGap
open DiskCovering.N20.Lower.Classification.CapacityGeometry DiskCovering.N20.Lower.Classification.SupportLines Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

theorem radiusUpper_lt_two_sevenths : radiusUpper < 2/7 := by
  norm_num [radiusUpper,radiusUpperQ]

theorem J_nonneg {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) : 0 ≤ J radiusUpper a := by
  have hT := radialT_gt_two radiusUpper_pos radiusUpper_lt_third ha0 ha
  unfold J
  apply div_nonneg _ (by positivity)
  exact add_nonneg (Real.arcsin_nonneg.mpr (one_div_nonneg.mpr (by linarith))) (Real.arccos_nonneg _)

theorem J_lt_three_tenths {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) (hT : radialT radiusUpper a ≤ 3) :
    J radiusUpper a < 3/10 := by
  have h := DiskCovering.N20.Lower.Classification.SupportLineActual.J_three_halves a ha0 ha hT
  linarith

namespace GuardedCycle
open Geometry.Basic (blend length length_le_of_sq_le sqNorm)

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

theorem origin_edge_data (hRU : R ≤ radiusUpper) (i : Fin E.k)
    (hnear : length (E.point i) ≤ radiusUpper ∨
      length (E.point (E.next i)) ≤ radiusUpper) :
    radialT radiusUpper (responsibility D (E.guard i)) ≤ 3 ∧
      ∀ p ∈ E.shadow i, ∀ q ∈ E.shadow i,
        angle p q ≤ 2*Real.pi*J radiusUpper (responsibility D (E.guard i)) := by
  have hrod := E.face_rods hRU i
  have hb := owner_radial D hRU (E.guard i)
  have hbUnit := owner_unit_radial D hRU (E.guard i)
  have ha0 := (responsibility_pos D (E.guard i)).le
  have ha := responsibility_physical D hRU (E.guard i)
  rcases hnear with hleft | hright
  · have hfirst := origin_edge_direction_diameter radiusUpper_pos radiusUpper_lt_two_sevenths
      ha0 ha hb hbUnit hrod.2.2 hrod.1 hrod.2.1 hleft
      (t := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hfirst.1,?_⟩
    intro p hp q hq
    obtain ⟨t,s,ht0,ht1,hs,rfl⟩ := hp
    obtain ⟨u,v,hu0,hu1,hv,rfl⟩ := hq
    rw [angle_pos_smul hs hv]
    exact (origin_edge_direction_diameter radiusUpper_pos radiusUpper_lt_two_sevenths
      ha0 ha hb hbUnit hrod.2.2 hrod.1 hrod.2.1 hleft ht0 ht1 hu0 hu1).2
  · have hfirst := origin_edge_direction_diameter radiusUpper_pos radiusUpper_lt_two_sevenths
      ha0 ha hb hbUnit hrod.2.2 hrod.2.1 hrod.1 hright
      (t := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hfirst.1,?_⟩
    intro p hp q hq
    obtain ⟨t,s,ht0,ht1,hs,rfl⟩ := hp
    obtain ⟨u,v,hu0,hu1,hv,rfl⟩ := hq
    rw [angle_pos_smul hs hv]
    have hswap (z : ℝ) : blend z (E.point i) (E.point (E.next i))=
        blend (1-z) (E.point (E.next i)) (E.point i) := by
      apply Prod.ext <;> dsimp [blend] <;> ring
    rw [hswap t,hswap u]
    exact (origin_edge_direction_diameter radiusUpper_pos radiusUpper_lt_two_sevenths
      ha0 ha hb hbUnit hrod.2.2 hrod.2.1 hrod.1 hright
      (by linarith : 0 ≤ 1-t) (by linarith : 1-t ≤ 1)
      (by linarith : 0 ≤ 1-u) (by linarith : 1-u ≤ 1)).2

theorem predecessor_ne (v : Fin E.k) : E.next.symm v ≠ v := by
  intro he
  have hedge := E.cycle.edge_mem (E.next.symm v)
  change (E.vertex (E.next.symm v),E.vertex (E.next (E.next.symm v))) ∈
    innerBoundary D.prepared.center at hedge
  rw [E.next.apply_symm_apply,he] at hedge
  exact (innerBoundary_simple D.prepared.toPreparedCover).1 _ hedge

theorem incident_near (v : Fin E.k) (hnear : length (E.point v) ≤ radiusUpper)
    (i : Fin E.k) (hi : i=E.next.symm v ∨ i=v) :
    length (E.point i) ≤ radiusUpper ∨ length (E.point (E.next i)) ≤ radiusUpper := by
  rcases hi with rfl | rfl
  · right
    simpa only [Equiv.apply_symm_apply] using hnear
  · exact Or.inl hnear

/-- The two distinguished J indices are the actual incoming and outgoing
edges at the same original centre. -/
theorem origin_budget (hRU : R ≤ radiusUpper) (v : Fin E.k)
    (hnear : length (E.point v) ≤ radiusUpper) :
    1 ≤ ∑ i, if i=E.next.symm v ∨ i=v
      then J radiusUpper (responsibility D (E.guard i))
      else F radiusUpper (responsibility D (E.guard i)) := by
  classical
  let w : Fin E.k → ℝ := fun i => if i=E.next.symm v ∨ i=v
    then J radiusUpper (responsibility D (E.guard i))
    else F radiusUpper (responsibility D (E.guard i))
  have hdata (i : Fin E.k) (hi : i=E.next.symm v ∨ i=v) :=
    E.origin_edge_data hRU i (E.incident_near v hnear i hi)
  apply DiskCovering.N20.Lower.Classification.SupportedCycle.ShadowBudget.budget E.shadow w
  · intro i
    dsimp [w]
    split_ifs
    · exact J_nonneg (responsibility_pos D _).le (responsibility_physical D hRU _)
    · exact F_nonneg (responsibility_pos D _).le (responsibility_physical D hRU _)
  · intro i
    dsimp [w]
    split_ifs with hi
    · exact (J_lt_three_tenths (responsibility_pos D _).le
        (responsibility_physical D hRU _) (hdata i hi).1).le
    · exact (F_lt_three_tenths (responsibility_pos D _).le
        (responsibility_physical D hRU _)).le
  · exact E.shadows_cover hRU
  · intro i p hp q hq
    dsimp [w]
    split_ifs with hi
    · exact (hdata i hi).2 p hp q hq
    · exact E.shadow_diameter hRU i hp hq

theorem origin_excluded_of_affine (hRU : R ≤ radiusUpper)
    (hK : E.usedOwners.card=E.k) {price bF bJ : ℝ} (hp : 0 ≤ price)
    (hF : ∀ a : ℝ, 0 ≤ a → a ≤ Real.arcsin radiusUpper/Real.pi →
      F radiusUpper a+price*a ≤ bF)
    (hJ : ∀ a : ℝ, 0 ≤ a → a ≤ Real.arcsin radiusUpper/Real.pi →
      radialT radiusUpper a ≤ 3 → J radiusUpper a+price*a ≤ bJ)
    (hstrict : ((E.k : ℝ)-2)*bF+2*bJ-
      price*(1-((D.cycle.count-E.k : ℕ) : ℝ)*arcUpper) < 1)
    (v : Fin E.k) : radiusUpper < length (E.point v) := by
  by_contra! hnear
  have hdata (i : Fin E.k) (hi : i=E.next.symm v ∨ i=v) :=
    E.origin_edge_data hRU i (E.incident_near v hnear i hi)
  apply DiskCovering.N20.Lower.Classification.AffineBudget.excludes_origin_budget
    (fun i => responsibility D (E.guard i)) (F radiusUpper) (J radiusUpper)
    (E.next.symm v) v (E.predecessor_ne v) hp
  · intro i _ _
    exact hF _ (responsibility_pos D _).le (responsibility_physical D hRU _)
  · constructor
    · exact hJ _ (responsibility_pos D _).le (responsibility_physical D hRU _)
        (hdata _ (Or.inl rfl)).1
    · exact hJ _ (responsibility_pos D _).le (responsibility_physical D hRU _)
        (hdata _ (Or.inr rfl)).1
  · exact E.responsibility_sum_of_all_distinct hRU hK
  · exact E.origin_budget hRU v hnear
  · exact hstrict

theorem origin_excluded_short12 (hRU : R ≤ radiusUpper)
    (hB : D.cycle.count=12) (hk : E.k=7) (v : Fin E.k) :
    radiusUpper < length (E.point v) := by
  have hshape := E.shape hRU
  have hK : E.usedOwners.card=E.k := by unfold DiskCovering.N20.Lower.Classification.CapacityLedger.Shape at hshape; omega
  apply E.origin_excluded_of_affine hRU hK (price := 4)
    (bF := 4817/10000) (bJ := 1903/5000) (by norm_num)
    (fun a ha0 ha => (DiskCovering.N20.Lower.Classification.SupportLineActual.F_four a ha0 ha).le)
    (fun a ha0 ha hT => (DiskCovering.N20.Lower.Classification.SupportLineActual.J_four a ha0 ha hT).le) _ v
  norm_num [hB,hk,arcUpper,arcUpperQ]

theorem origin_excluded_short13 (hRU : R ≤ radiusUpper)
    (hB : D.cycle.count=13) (hk : E.k=6) (v : Fin E.k) :
    radiusUpper < length (E.point v) := by
  have hshape := E.shape hRU
  have hK : E.usedOwners.card=E.k := by unfold DiskCovering.N20.Lower.Classification.CapacityLedger.Shape at hshape; omega
  apply E.origin_excluded_of_affine hRU hK (price := 3/2)
    (bF := 1361/5000) (bJ := 2333/10000) (by norm_num)
    (fun a ha0 ha => (DiskCovering.N20.Lower.Classification.SupportLineActual.F_three_halves a ha0 ha).le)
    (fun a ha0 ha hT => (DiskCovering.N20.Lower.Classification.SupportLineActual.J_three_halves a ha0 ha hT).le) _ v
  norm_num [hB,hk,arcUpper,arcUpperQ]

theorem actual_origin_inner (_E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    ∃ o ∈ interiorSites D.prepared.center,
      length (D.prepared.center o) ≤ D.workingRadius := by
  obtain ⟨o,ho⟩ := D.prepared.cover.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  have hnorm : sqNorm (D.prepared.center o) ≤ D.workingRadius^2 := by
    simpa [sqNorm,sqDist] using ho
  have hlen := length_le_of_sq_le D.workingRadius_pos.le hnorm
  refine ⟨o,mem_interiorSites.mpr ?_,hlen⟩
  intro hb
  have hfar := boundary_center_far D.prepared.cover hb
  have hsmall := (D.below_ceiling.trans_le hRU).trans radiusUpper_lt_half
  linarith

theorem extra_inner_of_origin_excluded (hRU : R ≤ radiusUpper)
    (hexcluded : ∀ v : Fin E.k, radiusUpper < length (E.point v)) :
    E.k+1 ≤ (interiorSites D.prepared.center).card := by
  classical
  obtain ⟨o,ho,hlen⟩ := E.actual_origin_inner hRU
  let vertices := Finset.univ.image E.vertex
  have hvertices : vertices ⊆ interiorSites D.prepared.center := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
    exact E.vertex_inner v
  have honot : o ∉ vertices := by
    intro hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hi
    have h := hexcluded v
    change radiusUpper < length (D.prepared.center (E.vertex v)) at h
    rw [hv] at h
    have hsmall := D.below_ceiling.trans_le hRU
    linarith
  have hsub : insert o vertices ⊆ interiorSites D.prepared.center := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ho
    · exact hvertices hi
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem honot] at h
  simpa only [vertices,Finset.card_image_of_injective _ E.cycle.vertex_injective,
    Finset.card_univ,Fintype.card_fin] using h

/-- All twenty actual sites are forced.  The two short cases have exactly
one real inner site off the support cycle; all other cases have none. -/
theorem count_twenty (hRU : R ≤ radiusUpper) :
    D.prepared.m=20 ∧
      ((D.cycle.count=12 ∧ (interiorSites D.prepared.center).card=8 ∧ E.k=8 ∧
          6≤E.usedOwners.card) ∨
       (D.cycle.count=12 ∧ (interiorSites D.prepared.center).card=8 ∧ E.k=7 ∧
          E.usedOwners.card=7) ∨
       (D.cycle.count=13 ∧ (interiorSites D.prepared.center).card=7 ∧ E.k=7 ∧
          5≤E.usedOwners.card) ∨
       (D.cycle.count=13 ∧ (interiorSites D.prepared.center).card=7 ∧ E.k=6 ∧
          E.usedOwners.card=6) ∨
       (D.cycle.count=14 ∧ (interiorSites D.prepared.center).card=6 ∧ E.k=6 ∧
          5≤E.usedOwners.card)) := by
  have hcount := boundary_card_add_interior_card D.prepared.center
  rw [← D.cycle.count_eq_boundary_card] at hcount
  exact DiskCovering.N20.Lower.Classification.CapacityLedger.count_twenty D.prepared.within_budget hcount E.k_upper (E.shape hRU)
    (fun hB hk => E.extra_inner_of_origin_excluded hRU
      (fun v => E.origin_excluded_short12 hRU hB hk v))
    (fun hB hk => E.extra_inner_of_origin_excluded hRU
      (fun v => E.origin_excluded_short13 hRU hB hk v))

end GuardedCycle
end
end DiskCovering.N20.Lower.Classification.SupportedCycle
