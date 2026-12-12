module

public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! A radius-4ρ circle footprint whose center has modulus at least
1-2ρ costs strictly less than half a turn minus one original disk's
universal footprint. This uses the exact factor (1-4ρ)(1+ρ), so the
strict gain comes from the actual ρ<1/4, without a decimal price.
Two such original clusters together with at most two remaining owners
cannot cover the whole unit circle.
-/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (rho_quarter unit_circle_owner)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem sharp_radial_cluster_width {w : Point} (hw : 1-2*D.rho≤length w) :
    DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w)<
      1/2-Real.arcsin D.rho/Real.pi := by
  let d:=length w
  let c:=(d^2+1^2-(4*D.rho)^2)/(2*d*1)
  have hd : 1/2<d := by dsimp only [d];linarith [D.rho_quarter]
  have hd0 : 0<d := by linarith
  have hpositive : 0<2*(1-4*D.rho)*(1+D.rho) :=
    mul_pos (by linarith [D.rho_quarter]) (by linarith [D.radius_nonneg])
  have hstep : 0≤(d-(1-2*D.rho))*(d+(1-2*D.rho)-2*D.rho) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr hw
    · linarith [D.rho_quarter]
  have hratio : D.rho<c := by
    dsimp only [c]
    apply (lt_div_iff₀ (by positivity : 0<2*d*1)).2
    nlinarith only [hpositive,hstep]
  have hangle : Real.arccos c<Real.arccos D.rho := by
    by_cases hc : c≤1
    · exact Real.strictAntiOn_arccos
        ⟨by linarith [D.radius_nonneg],by linarith [D.rho_quarter]⟩
        ⟨by linarith [D.radius_nonneg],hc⟩ hratio
    · rw [Real.arccos_of_one_le (le_of_lt (lt_of_not_ge hc))]
      exact Real.arccos_pos.mpr (by linarith [D.rho_quarter])
  change Real.arccos c/Real.pi<1/2-Real.arcsin D.rho/Real.pi
  calc
    Real.arccos c/Real.pi<Real.arccos D.rho/Real.pi :=
      div_lt_div_of_pos_right hangle Real.pi_pos
    _=1/2-Real.arcsin D.rho/Real.pi := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      field_simp [Real.pi_ne_zero]

private theorem radial_owner_footprint (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hK : ∀ j∈K,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    {j : Fin D.B} (hj : j∈K) {t : ℝ}
    (ht : sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w)
      (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w)) t := by
  have hlen : length (vsub (boundaryPoint t) (D.center (D.boundary.owner j)))≤D.rho := by
    apply length_le_of_sq_le (p:=vsub (boundaryPoint t) (D.center (D.boundary.owner j)))
      D.radius_nonneg
    change sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2
    exact ht
  have htriangle:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) w
  have he:=length_sq (vsub (boundaryPoint t) w)
  change (length (vsub (boundaryPoint t) w))^2=sqDist (boundaryPoint t) w at he
  have hn:=length_nonneg (vsub (boundaryPoint t) w)
  have hnear:=hK j hj
  have hdist : sqDist (boundaryPoint t) w≤(4*D.rho)^2 := by
    nlinarith [D.radius_nonneg]
  have hdist' : sqDist (vsmul 1 (boundaryPoint t)) w≤(4*D.rho)^2 := by
    simpa only [vsmul,one_mul] using hdist
  exact DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num)
    (by linarith [D.rho_quarter] : 0<length w) hdist'

theorem two_radial_clusters_budget (S T : Finset (Fin D.B)) (w p : Point)
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) :
    1≤DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w)+
      DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length p)+
      ((D.B-(S∪T).card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\(S∪T)
  let J := Fin 2 ⊕ {j // j∈remaining}
  let c : J→Point := Sum.elim ![w,p] (fun j=>D.center (D.boundary.owner j.val))
  let cost : J→ℝ := Sum.elim
    ![DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w),
      DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length p)]
    (fun _=>Real.arcsin D.rho/Real.pi)
  have hcost : ∀ j,cost j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i =>
      fin_cases i <;> exact DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _
    | inr i =>
      have h0 : 0≤Real.arcsin D.rho := by
        simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
      refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.arcsin_le_pi_div_two D.rho,Real.pi_pos]
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) (cost j) t := by
    intro t _
    obtain ⟨j,hj⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    by_cases hs : j∈S
    · exact ⟨Sum.inl 0,(radial_owner_footprint D) S w hw hS hs hj⟩
    · by_cases ht : j∈T
      · exact ⟨Sum.inl 1,(radial_owner_footprint D) T p hp hT ht hj⟩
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

/-- The two radial clusters each save strictly more than one remaining
owner footprint from a half-circle. Therefore two remaining owners
cannot restore one full turn. -/
theorem no_two_radial_clusters (S T : Finset (Fin D.B))
    (hcount : D.B≤(S∪T).card+2) (w p : Point)
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) : False := by
  have h:=(two_radial_clusters_budget D) S T w p hw hp hS hT
  have hs:=(sharp_radial_cluster_width D) hw
  have ht:=(sharp_radial_cluster_width D) hp
  have hn : D.B-(S∪T).card≤2 := by omega
  have hnR : ((D.B-(S∪T).card : ℕ) : ℝ)≤2 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  linarith only [h,hs,ht,hm]

/-- The second footprint may come from a different actual geometry.
The caller supplies its genuine pointwise containment; all responsibility
owners outside the exact union are still charged individually. -/
theorem radial_footprint_pair_budget (S T : Finset (Fin D.B))
    (w p : Point) (β : ℝ) (hw : 1-2*D.rho≤length w)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hβ : β∈Set.Icc (0 : ℝ) 1)
    (hT : ∀ j∈T,∀ t : ℝ,
      sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2 →
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p) β t) :
    1≤DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w)+β+
      ((D.B-(S∪T).card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\(S∪T)
  let J := Fin 2 ⊕ {j // j∈remaining}
  let c : J→Point := Sum.elim ![w,p] (fun j=>D.center (D.boundary.owner j.val))
  let cost : J→ℝ := Sum.elim
    ![DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w),β]
    (fun _=>Real.arcsin D.rho/Real.pi)
  have hcost : ∀ j,cost j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i =>
      fin_cases i
      · exact DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _
      · exact hβ
    | inr i =>
      have h0 : 0≤Real.arcsin D.rho := by
        simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
      refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.arcsin_le_pi_div_two D.rho,Real.pi_pos]
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) (cost j) t := by
    intro t _
    obtain ⟨j,hj⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    by_cases hs : j∈S
    · exact ⟨Sum.inl 0,(radial_owner_footprint D) S w hw hS hs hj⟩
    · by_cases ht : j∈T
      · exact ⟨Sum.inl 1,hT j ht t hj⟩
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

theorem arcsin_four_radius_lt_half : Real.arcsin (4*D.rho)/Real.pi<1/2 := by
  have h:= (Real.arcsin_lt_iff_lt_sin
    (show 4*D.rho∈Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [D.radius_nonneg,D.rho_quarter])
    (show Real.pi/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_pos])).2
    (show 4*D.rho<Real.sin (Real.pi/2) by
      rw [Real.sin_pi_div_two];linarith [D.rho_quarter])
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith only [h]

/-- An OII radial cluster and an arbitrary actual III-face cluster
cannot leave only one original owner outside their union. -/
theorem no_radial_face_cluster (S T : Finset (Fin D.B))
    (hcount : D.B≤(S∪T).card+1) (w p : Point)
    (hw : 1-2*D.rho≤length w)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) : False := by
  have hfour0 : 0≤Real.arcsin (4*D.rho)/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin
      (show 0≤4*D.rho by linarith [D.radius_nonneg])
  have hfoot (j : Fin D.B) (hj : j∈T) (t : ℝ)
      (ht : sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2) :
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p)
        (Real.arcsin (4*D.rho)/Real.pi) t := by
    have hlen : length (vsub (boundaryPoint t) (D.center (D.boundary.owner j)))≤D.rho := by
      apply length_le_of_sq_le (p:=vsub (boundaryPoint t) (D.center (D.boundary.owner j)))
        D.radius_nonneg
      change sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2
      exact ht
    have htriangle:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) p
    have he:=length_sq (vsub (boundaryPoint t) p)
    change (length (vsub (boundaryPoint t) p))^2=sqDist (boundaryPoint t) p at he
    have hn:=length_nonneg (vsub (boundaryPoint t) p)
    have hnear:=hT j hj
    have hdist : sqDist (boundaryPoint t) p≤(4*D.rho)^2 := by
      nlinarith [D.radius_nonneg]
    exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap
      (by linarith [D.radius_nonneg] : 0≤4*D.rho)
      (by linarith [D.rho_quarter]) hdist
  have h:=(radial_footprint_pair_budget D) S T w p (Real.arcsin (4*D.rho)/Real.pi)
    hw hS ⟨hfour0,((arcsin_four_radius_lt_half D)).le.trans (by norm_num)⟩ hfoot
  have hs:=(sharp_radial_cluster_width D) hw
  have ht:=(arcsin_four_radius_lt_half D)
  have hn : D.B-(S∪T).card≤1 := by omega
  have hnR : ((D.B-(S∪T).card : ℕ) : ℝ)≤1 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  linarith only [h,hs,ht,hm]

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
