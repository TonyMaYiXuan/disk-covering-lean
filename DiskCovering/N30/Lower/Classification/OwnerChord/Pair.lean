module

public import DiskCovering.N30.Lower.Classification.OwnerChord.Quadrilateral
public import DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry
meta import DiskCovering.N30.Lower.Classification.OwnerChord.Quadrilateral
meta import DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChord
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.Individual.PhysicalFloor
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem ordinary_tariff : DiskCovering.N30.Lower.Classification.AngleSupport.check 1.36 0.2358 17 0 (1/2)=true:=by native_decide

theorem turn_eq {i : Fin D.B} {k : ℕ} (small : k≤4) (inRange : k≤D.B) (hU : D.rho<upperRadius)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) :
    (∑ o∈steps D i k,edgeTurn D o)=DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  let l:=D.B-k
  have eq : k+l=D.B:=by dsimp [l];omega
  have rest:=remaining D eq small hU edge
  have all : arcTurn D i 0 (k+l)=2*Real.pi:=(congrArg (arcTurn D i 0) eq).trans (full_angle D i)
  rw [show arcTurn D i 0 (k+l)=arcTurn D i 0 k+arcTurn D i k l by simp only [arcTurn,zero_add,Finset.sum_range_add]] at all
  rw [steps,Finset.sum_image (path_injOn D i inRange)]
  have e : (∑ t∈Finset.range k,edgeTurn D (path D i t))=arcTurn D i 0 k:=by
    simp only [arcTurn,point,zero_add,path_step,edgeTurn]
  linarith only [e,rest,all]

private theorem cost {i : Fin D.B} {k : ℕ} (small : k≤4) (inRange : k≤D.B) (hU : D.rho<upperRadius)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) :
    1.36*(∑ o∈steps D i k,edgeTurn D o) ≤ cross (point D i 0) (point D i k)+(1.36-0.578)*0.5654 := by
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  have turn:=turn_eq D small inRange hU edge
  have non : 0 ≤ d := by
    change 0 ≤ DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k)
    rw [←turn]
    exact Finset.sum_nonneg (fun t _ => (DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU t).1)
  have hi : d≤0.5654:= (le_abs_self d).trans (outer_chord_gap D hU edge).le
  have far (j : Fin D.B) : 1-upperRadius≤length (D.center (D.boundary.owner j)):=
    (sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary j))
  have prod : (1-upperRadius)*(1-upperRadius)≤length a*length b:=
    mul_le_mul (far _) (far _) (by norm_num [upperRadius,upperRadiusQ]) (length_nonneg _)
  have sine : (1-(0.5654:ℝ)^2/6)*d≤Real.sin d:=by
    have mono:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ non hi 2) non
    nlinarith only [Real.sin_ge_sub_cube non,mono]
  have low:=mul_le_mul prod sine (mul_nonneg (by norm_num : (0:ℝ)≤1-0.5654^2/6) non)
    (mul_nonneg (length_nonneg _) (length_nonneg _))
  change _≤length a*length b*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value a b) at low
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at low
  rw [turn];change 1.36*d≤cross a b+_
  norm_num [upperRadius,upperRadiusQ] at low
  linarith only [low,hi,non]

/-- Price two disjoint short arcs and their actual disjoint face sets on one disk. A
span-three quadrilateral cannot share the owner circle with a separate triangle
ear or a second quadrilateral. -/
theorem no_disjoint_large (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius)
    {i j : Fin D.B} {k : ℕ} (lo : 2≤k) (hi : k≤3)
    (P : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 3)))
    (Q : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (path D j k)))
    (hS : Disjoint (steps D i 3) (steps D j k)) (hF : Disjoint (cap D P) (cap D Q)) : False := by
  let E:=Finset.univ\(steps D i 3∪steps D j k)
  let F:=Finset.univ\(cap D P∪cap D Q)
  have diagP:=internal_eighteen D hb (by decide) (by decide) P
  have diagQ:=internal_eighteen D hb lo (by omega) Q
  have nE : E.card≤13:=by
    change (Finset.univ\_).card≤_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint hS,
      steps_card D i (by omega),steps_card D j (by omega)]
    omega
  obtain ⟨f,g,fg,capP,_⟩:=quadrilateral D hb hn hU P
  have pos : 0<(cap D Q).card:=by
    have inside : j∈steps D j k:=Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
    have hit:=arc_mem D Q diagQ (by omega) j inside
    obtain ⟨f,hf,_⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hit).1
    exact Finset.card_pos.mpr ⟨f,hf⟩
  have nF : F.card≤37:=by
    change (Finset.univ\_).card≤_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _,
      Finset.card_union_of_disjoint hF,capP,Finset.card_pair fg]
    have faces:=(diagram_faces D).2
    omega
  have billed:=Finset.sum_le_sum (s:=F) (fun f _=>face_charge_le D hU f)
  change (∑ f∈F,faceFlux D f)≤_ at billed
  rw [Finset.sum_const,nsmul_eq_mul] at billed
  have fcap:=mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤37 by exact_mod_cast nF)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ]:0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  have ordinary (t : Fin D.B) : 1.36*edgeTurn D t≤edgeCross D t+0.2358:=by
    obtain ⟨hg,hh,unit,geo,cr⟩:=switch_angle_budget D hU t
    exact (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support ordinary_tariff (by norm_num) (by norm_num) hg hh unit geo).trans_eq
      (congrArg (fun z:ℝ=>z+(0.2358:ℚ)) cr.symm)
  have localBill:=Finset.sum_le_sum (s:=E) (fun t _=>ordinary t)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at localBill
  have ec : (E.card:ℝ)≤13:=by exact_mod_cast nE
  have et:=Finset.sum_sdiff (Finset.subset_univ (steps D i 3∪steps D j k)) (f:=edgeTurn D)
  rw [Finset.sum_union hS,full_turns D] at et
  change (∑ t∈E,edgeTurn D t)+_=2*Real.pi at et
  have eb:=Finset.sum_sdiff (Finset.subset_univ (steps D i 3∪steps D j k)) (f:=edgeCross D)
  rw [Finset.sum_union hS] at eb
  change (∑ t∈E,edgeCross D t)+_=_ at eb
  have ff:=Finset.sum_sdiff (Finset.subset_univ (cap D P∪cap D Q)) (f:=faceFlux D)
  rw [Finset.sum_union hF,full_flux D] at ff
  have cp:=integrated D P diagP (by omega) (edgeFlux D) (fun a b=>by dsimp [edgeFlux,cross];ring)
  have cq:=integrated D Q diagQ (by omega) (edgeFlux D) (fun a b=>by dsimp [edgeFlux,cross];ring)
  change (∑ f∈cap D P,faceFlux D f)=(∑ t∈steps D i 3,edgeCross D t)-cross (point D i 0) (point D i 3) at cp
  change (∑ f∈cap D Q,faceFlux D f)=(∑ t∈steps D j k,edgeCross D t)-cross (point D j 0) (point D j k) at cq
  rw [cp,cq] at ff
  change (∑ f∈F,faceFlux D f)+_=_ at ff
  have p:=cost D (by decide) (by omega) hU P
  have q:=cost D (by omega) (by omega) hU Q
  norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] at fcap billed
  linarith only [Real.pi_gt_d6,et,eb,localBill,ec,ff,p,q,fcap,billed]

end
end DiskCovering.N30.Lower.Classification.OwnerChord
