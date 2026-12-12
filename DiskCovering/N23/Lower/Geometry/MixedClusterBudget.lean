module

public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! A radial OII cluster can be combined with another actual small
cluster on the same unit circle. The original-owner union is removed
once, even if the clusters overlap. This permits a seven-owner adjacent
fan cluster to be used with a separate cap or a five-owner fan, without
pretending that either group alone covers a prescribed responsibility arc.
-/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (arcsin_radius_lt_cap arcsin_three_radius_lt arcsin_two_radius_lt rho_quarter unit_circle_owner)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- One radius-4ρ footprint with its genuine radial bound, one arbitrary
radius-R footprint, and the original owners outside their union. -/
theorem radial_small_cluster_budget (S T : Finset (Fin D.B))
    (w p : Point) (R : ℝ)
    (hw : 1-2*D.rho≤length w)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hR0 : 0≤R) (hR1 : R<1)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)+D.rho≤R) :
    1≤(43/100 : ℝ)+Real.arcsin R/Real.pi+
      ((D.B-(S∪T).card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\(S∪T)
  let J := Fin 2 ⊕ {j // j∈remaining}
  let c : J→Point := Sum.elim ![w,p] (fun j=>D.center (D.boundary.owner j.val))
  let cost : J→ℝ := Sum.elim ![43/100,Real.arcsin R/Real.pi]
    (fun _=>Real.arcsin D.rho/Real.pi)
  have ratio_mem {r : ℝ} (hr : 0≤r) : Real.arcsin r/Real.pi∈Set.Icc (0 : ℝ) 1 := by
    have h0 : 0≤Real.arcsin r := by
      simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
    refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.arcsin_le_pi_div_two r,Real.pi_pos]
  have hcost : ∀ j,cost j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i =>
      fin_cases i
      · norm_num [cost]
      · exact ratio_mem hR0
    | inr i => exact ratio_mem D.radius_nonneg
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) (cost j) t := by
    intro t _
    obtain ⟨j,hj⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    have hjlen : length (vsub (boundaryPoint t) (D.center (D.boundary.owner j)))≤D.rho := by
      apply length_le_of_sq_le (p:=vsub (boundaryPoint t) (D.center (D.boundary.owner j)))
        D.radius_nonneg
      change sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2
      exact hj
    by_cases hs : j∈S
    · refine ⟨Sum.inl 0,(radial_cluster_footprint D) hw ?_⟩
      have ht:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) w
      have he:=length_sq (vsub (boundaryPoint t) w)
      change (length (vsub (boundaryPoint t) w))^2=sqDist (boundaryPoint t) w at he
      have hn:=length_nonneg (vsub (boundaryPoint t) w)
      have hh:=hS j hs
      change sqDist (boundaryPoint t) w ≤ _
      nlinarith [D.radius_nonneg]
    · by_cases ht : j∈T
      · refine ⟨Sum.inl 1,?_⟩
        have htriangle:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) p
        have he:=length_sq (vsub (boundaryPoint t) p)
        change (length (vsub (boundaryPoint t) p))^2=sqDist (boundaryPoint t) p at he
        have hn:=length_nonneg (vsub (boundaryPoint t) p)
        have hh:=hT j ht
        have hdist : sqDist (boundaryPoint t) p≤R^2 := by nlinarith
        exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap hR0 hR1 hdist
      · have hremaining : j∈remaining := by
          apply Finset.mem_sdiff.mpr
          exact ⟨Finset.mem_univ _,by simpa only [Finset.mem_union,not_or] using And.intro hs ht⟩
        refine ⟨Sum.inr ⟨j,hremaining⟩,?_⟩
        exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap D.radius_nonneg
          (by linarith [D.rho_quarter]) hj
  have h:=DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) cost
    (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem (c j)) hcost hcover
  have hc : remaining.card=D.B-(S∪T).card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
  simpa only [J,cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,hc] using h

/-- A seven-owner radial fan cluster and a disjoint true cap have union
size ten. The formulation also allows larger or overlapping sets whose
actual union still has at least ten original owners. -/
theorem b15_no_radial_cap_cluster (hB : D.B=15)
    (S T : Finset (Fin D.B)) (hcount : 10≤(S∪T).card)
    (w p : Point) (hw : 1-2*D.rho≤length w)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤D.rho) : False := by
  have h:=(radial_small_cluster_budget D) S T w p (2*D.rho) hw hS
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj;linarith [hT j hj])
  have hn : D.B-(S∪T).card≤5 := by omega
  have hnR : ((D.B-(S∪T).card : ℕ) : ℝ)≤5 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  have ha:=D.arcsin_radius_lt_cap
  have htwo:=D.arcsin_two_radius_lt
  have hbudget : (43/100 : ℝ)+1/6+5*(gapCap : ℝ)<1 := by norm_num [gapCap]
  linarith only [h,hm,ha,htwo,hbudget]

/-- The second group is a genuine radius-3ρ footprint. For example a
five-owner outer fan and a disjoint seven-owner radial cluster satisfy
the required original-owner union count twelve. -/
theorem b15_no_radial_five_cluster (hB : D.B=15)
    (S T : Finset (Fin D.B)) (hcount : 12≤(S∪T).card)
    (w p : Point) (hw : 1-2*D.rho≤length w)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤2*D.rho) : False := by
  have h:=(radial_small_cluster_budget D) S T w p (3*D.rho) hw hS
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj;linarith [hT j hj])
  have hn : D.B-(S∪T).card≤3 := by omega
  have hnR : ((D.B-(S∪T).card : ℕ) : ℝ)≤3 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  have ha:=D.arcsin_radius_lt_cap
  have hthree:=D.arcsin_three_radius_lt
  have hbudget : (43/100 : ℝ)+27/100+3*(gapCap : ℝ)<1 := by norm_num [gapCap]
  linarith only [h,hm,ha,hthree,hbudget]

theorem radial_cap_budget_exact :
    (43/100 : ℚ)+1/6+5*gapCap=2996231429/3000000000 ∧
      (43/100 : ℚ)+1/6+5*gapCap<1 := by norm_num [gapCap]

theorem radial_five_budget_exact :
    (43/100 : ℚ)+27/100+3*gapCap=4706231429/5000000000 ∧
      (43/100 : ℚ)+27/100+3*gapCap<1 := by norm_num [gapCap]

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
