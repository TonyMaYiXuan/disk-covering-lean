module

public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! Two actual radial OII witnesses at distance at most 2ρ have polar
separation less than one sixth of a turn. Their radius-4ρ footprints
therefore fit in one cap of width 43/100+1/6, including the zero seam.
The centers and owner union are the original ones. No independence of
the two clusters, equal radial distance, or prescribed phase is assumed.
-/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (arcsin_radius_lt_cap rho_quarter unit_circle_owner)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (gapCap)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqDist_eq vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem close_radial_witness_angle {w p : Point}
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hwp : length (vsub w p)≤2*D.rho) :
    DiskCovering.Geometry.Basic.VectorAngle.angle w p<Real.pi/3 := by
  have hbase : 0≤1-2*D.rho := by linarith [D.rho_quarter]
  have hproduct := mul_le_mul hw hp hbase (hbase.trans hw)
  have hmargin : (2*D.rho)^2<length w*length p := by
    nlinarith [D.rho_quarter]
  have hnorm := length_sq (vsub w p)
  change (length (vsub w p))^2=sqDist w p at hnorm
  have hdist : sqDist w p≤(2*D.rho)^2 := by
    nlinarith [length_nonneg (vsub w p),D.radius_nonneg]
  rw [sqDist_eq,←length_sq w,←length_sq p] at hdist
  have hdot : length w*length p<2*dot w p := by
    nlinarith [sq_nonneg (length w-length p)]
  by_contra hbad
  have hge : Real.pi/3≤DiskCovering.Geometry.Basic.VectorAngle.angle w p := le_of_not_gt hbad
  have hcos := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi/3∈Set.Icc (0 : ℝ) Real.pi by
      constructor <;> linarith [Real.pi_pos])
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w p) hge
  rw [Real.cos_pi_div_three] at hcos
  have hprod0 : 0≤length w*length p :=
    mul_nonneg (length_nonneg w) (length_nonneg p)
  have hmul := mul_le_mul_of_nonneg_left hcos hprod0
  have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram w p
  nlinarith only [hdot,hmul,hgram]

/-- The polar separation is recovered from the actual points, with its
integral lift. It is not supplied as a cap-placement premise. -/
theorem close_radial_witness_cap {w p : Point}
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hwp : length (vsub w p)≤2*D.rho) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (1/3)
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p) := by
  have hw0 : 0<length w := by linarith [D.rho_quarter]
  have hp0 : 0<length p := by linarith [D.rho_quarter]
  have hpolar := DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase hw0
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep w hw0) (q:=p)
  have hphase : 2*Real.pi*DiskCovering.Geometry.CentralPatch.DiskRayCone.center p=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase p := by
    dsimp only [DiskCovering.Geometry.CentralPatch.DiskRayCone.center]
    field_simp [Real.pi_ne_zero]
  have hray : p=vsmul (length p) (boundaryPoint (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p)) := by
    calc
      p=polarPoint (length p) (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase p) := DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep p hp0
      _=vsmul (length p) (boundaryPoint (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p)) := by
        simp only [polarPoint,vsmul,boundaryPoint,hphase]
  apply DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_of_phase hpolar hray hp0
  rw [show DiskCovering.Geometry.CentralPatch.DiskRayCone.phase w+DiskCovering.Geometry.Basic.SignedAngle.value w p-DiskCovering.Geometry.CentralPatch.DiskRayCone.phase w=
    DiskCovering.Geometry.Basic.SignedAngle.value w p by ring,DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  linarith [(close_radial_witness_angle D) hw hp hwp]

/-- A pair of equal-width caps whose centers are at circular distance
at most ε fits in one width v+ε cap. Normalization retains seam crossings. -/
theorem merge_periodic_caps {a b v ε : ℝ}
    (hcenters : DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap a (2*ε) b) :
    ∃ c∈Set.Icc (0 : ℝ) 1,∀ t : ℝ,
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap a v t ∨
        DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap b v t →
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap c (v+ε) t := by
  obtain ⟨k,hk⟩:=hcenters
  let δ:=b-a-(k : ℝ)
  let mid:=a+δ/2
  have hδ : -ε≤δ ∧ δ≤ε := by
    have h:=abs_le.mp hk
    dsimp only [δ]
    constructor <;> linarith [h.1,h.2]
  refine ⟨DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter mid,DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter_mem mid,?_⟩
  intro t ht
  apply (DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_normalize_iff mid (v+ε) t).2
  rcases ht with ht | ht
  · obtain ⟨m,hm⟩:=ht
    refine ⟨m,?_⟩
    have hm':=abs_le.mp hm
    have he : t-mid-(m : ℝ)=(t-a-(m : ℝ))-δ/2 := by dsimp only [mid];ring
    rw [he]
    apply abs_le.mpr
    constructor <;> linarith [hm'.1,hm'.2,hδ.1,hδ.2]
  · obtain ⟨m,hm⟩:=ht
    refine ⟨m+k,?_⟩
    have hm':=abs_le.mp hm
    have he : t-mid-((m+k : ℤ) : ℝ)=(t-b-(m : ℝ))+δ/2 := by
      dsimp only [mid,δ]
      push_cast
      ring
    rw [he]
    apply abs_le.mpr
    constructor <;> linarith [hm'.1,hm'.2,hδ.1,hδ.2]

private theorem owner_mem_radial_cap (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hK : ∀ j∈K,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    {j : Fin D.B} (hj : j∈K) {t : ℝ}
    (ht : sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (43/100) t := by
  apply (radial_cluster_footprint D) hw
  have hl : length (vsub (boundaryPoint t) (D.center (D.boundary.owner j)))≤D.rho := by
    apply length_le_of_sq_le (p:=vsub (boundaryPoint t) (D.center (D.boundary.owner j)))
      D.radius_nonneg
    change sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2
    exact ht
  have htriangle:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) w
  have he:=length_sq (vsub (boundaryPoint t) w)
  change (length (vsub (boundaryPoint t) w))^2=sqDist (boundaryPoint t) w at he
  have hn:=length_nonneg (vsub (boundaryPoint t) w)
  have hnear:=hK j hj
  nlinarith [D.radius_nonneg]

theorem close_radial_clusters_budget (S T : Finset (Fin D.B)) (w p : Point)
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hwp : length (vsub w p)≤2*D.rho)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) :
    1≤(43/100 : ℝ)+1/6+
      ((D.B-(S∪T).card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  have hcenters : DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (2*(1/6))
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.center p) := by
    norm_num
    exact (close_radial_witness_cap D) hw hp hwp
  obtain ⟨mid,hmid,hmerge⟩:=merge_periodic_caps (v:=43/100) hcenters
  let remaining := (Finset.univ : Finset (Fin D.B))\(S∪T)
  let J := Fin 1 ⊕ {j // j∈remaining}
  let c : J→ℝ := Sum.elim (fun _=>mid)
    (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner j.val)))
  let cost : J→ℝ := Sum.elim (fun _=>43/100+1/6)
    (fun _=>Real.arcsin D.rho/Real.pi)
  have hcost : ∀ j,cost j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i => norm_num [cost]
    | inr i =>
      have h0 : 0≤Real.arcsin D.rho := by
        simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
      refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.arcsin_le_pi_div_two D.rho,Real.pi_pos]
  have hcenter : ∀ j,c j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i => exact hmid
    | inr i => exact DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (c j) (cost j) t := by
    intro t _
    obtain ⟨j,hj⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    by_cases hs : j∈S
    · exact ⟨Sum.inl 0,hmerge t (Or.inl ((owner_mem_radial_cap D) S w hw hS hs hj))⟩
    · by_cases ht : j∈T
      · exact ⟨Sum.inl 0,hmerge t (Or.inr ((owner_mem_radial_cap D) T p hp hT ht hj))⟩
      · have hremaining : j∈remaining := by
          apply Finset.mem_sdiff.mpr
          exact ⟨Finset.mem_univ _,by simpa only [Finset.mem_union,not_or] using And.intro hs ht⟩
        refine ⟨Sum.inr ⟨j,hremaining⟩,?_⟩
        exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap D.radius_nonneg
          (by linarith [D.rho_quarter]) hj
  have h:=DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths c cost hcenter hcost hcover
  have hc : remaining.card=D.B-(S∪T).card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
  simpa only [J,cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_one,one_mul,hc] using h

theorem no_close_radial_clusters (S T : Finset (Fin D.B))
    (hcount : D.B≤(S∪T).card+5) (w p : Point)
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hwp : length (vsub w p)≤2*D.rho)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) : False := by
  have h:=(close_radial_clusters_budget D) S T w p hw hp hwp hS hT
  have hn : D.B-(S∪T).card≤5 := by omega
  have hnR : ((D.B-(S∪T).card : ℕ) : ℝ)≤5 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  have ha:=D.arcsin_radius_lt_cap
  have hbudget : (43/100 : ℝ)+1/6+5*(gapCap : ℝ)<1 := by norm_num [gapCap]
  linarith only [h,hm,ha,hbudget]

theorem b15_no_close_radial_clusters (hB : D.B=15)
    (S T : Finset (Fin D.B)) (hcount : 10≤(S∪T).card)
    (w p : Point)
    (hw : 1-2*D.rho≤length w) (hp : 1-2*D.rho≤length p)
    (hwp : length (vsub w p)≤2*D.rho)
    (hS : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho)
    (hT : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) p)≤3*D.rho) : False :=
  (no_close_radial_clusters D) S T (by omega) w p hw hp hwp hS hT

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
