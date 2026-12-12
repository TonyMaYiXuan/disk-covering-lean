module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEarPrice
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Budget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.Classification.BoundaryFacePrices B17Profile.Outer.SeventeenProfile
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- A genuine OOO and its SOO neighbor lie on the same side of an
owner--nonowner--owner separator. Their common OO chord is absent from its boundary. -/
theorem same_side {i j : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) {f : D.Face}
    (ear : Ear D f j) (mx : ¬IsOwnerFace D f) : f∈capFaces D P ↔ face D j∈capFaces D P:=by
  have fg : f≠face D j:=fun h=>mx (h.symm ▸ ear.pure)
  have step₂ : path D j 2=N D (N D j):=by rw [path_step D j 1,path_step D j 0]; rfl
  have a:=ear.endpoints.1
  have b : O D (path D j 2)∈f.val:=step₂ ▸ ear.endpoints.2
  have adj:=original_pair D (step₂ ▸ ear.distinct : O D j≠O D (path D j 2)) a b
  let E := edgeOfAdjacent adj
  have te : touch (face D j) E := by
    have A := (boundary_labels D j).1
    have B := (boundary_labels D (N D j)).2.1
    rw [ear.same] at B
    exact Finset.insert_subset_iff.mpr ⟨A,Finset.singleton_subset_iff.mpr (step₂ ▸ B)⟩
  have tf : touch f E := Finset.insert_subset_iff.mpr ⟨a,Finset.singleton_subset_iff.mpr b⟩
  have off (v : Fin D.B) : E≠outerRod D v := by
    intro eq'
    rw [eq'] at te tf
    exact fg (common_outer_impossible D v (tf (Finset.mem_insert_self _ _))
      (tf (by simp [outerRod,edgeOfAdjacent])) (te (Finset.mem_insert_self _ _)) (te (by simp [outerRod,edgeOfAdjacent])))
  have pm : P.middle∉E.val := by
    simp only [E,edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h) <;> exact (Finset.mem_sdiff.mp P.inside).2 (h ▸ D.boundary.owner_boundary _)
  have noL : E≠edgeOfAdjacent P.left.symm := fun h=>pm (by rw [h]; simp [edgeOfAdjacent])
  have noR : E≠edgeOfAdjacent P.right.symm := fun h=>pm (by rw [h]; simp [edgeOfAdjacent])
  have arc : arcChain D i k E=0 := by
    simp only [arcChain,Finset.sum_apply]
    exact Finset.sum_eq_zero (fun t _=>ite_eq_right (off _))
  have zero : edgeCoefficient (coefficients D P) E=0 := by rw [cap_edge]; simp [capChain,arc,atom,noL,noR]
  constructor <;> intro inside <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _,?_⟩
  · exact nonzero_across_edge D.normalizedCover _ E zero tf te (Finset.mem_filter.mp inside).2
  · exact nonzero_across_edge D.normalizedCover _ E zero te tf (Finset.mem_filter.mp inside).2

theorem outside_recipient {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {e : D.Face} (he : e∈outsideFaces D P) (pure : IsOwnerFace D e) (h16 : D.B=16) (hU : D.rho<upperRadius) :
    ∃ (j : Fin D.B) (f : D.Face) (_ : Bridge D j (path D j 2)), Ear D f j ∧ face D j=e ∧
      f∈outsideFaces D P ∧ f≠e ∧
      VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (path D j 2)) := by
  let span := mixed_span_sixteen D h16 hU
  obtain ⟨f,H,m⟩ := owner_touch_mixed D span ⟨P.middle,P.inside⟩ e pure
  have hf := layer_of_link D pure H m
  obtain ⟨j,s|ear⟩ := bundle D span hf
  · exact (single_no_ear D hf s pure H).elim
  have eq := double_ear_unique D hf ear pure H
  have fg : f≠e := fun same=>m (same ▸ pure)
  obtain ⟨z,hzf,hz⟩ := Finset.not_subset.mp m
  have z' (t : Fin D.B) : z≠D.boundary.owner t := fun h=>hz (h ▸ D.boundary.owner_boundary t)
  have step₂ : path D j 2=D.boundary.next (D.boundary.next j) := by rw [path_step D j 1,path_step D j 0]; rfl
  have a := ear.endpoints.1
  have b : D.boundary.owner (path D j 2)∈f.val := step₂ ▸ ear.endpoints.2
  have ab : D.boundary.owner j≠D.boundary.owner (path D j 2) := step₂ ▸ ear.distinct
  have adj := original_pair D ab a b
  let Q : Bridge D j (path D j 2) := ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩,
    original_pair D (z' _).symm a hzf,original_pair D (z' _) hzf b⟩
  refine ⟨j,f,Q,ear,eq.symm,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,fg,adj⟩
  exact fun hc=>(Finset.mem_sdiff.mp he).2 (eq.symm ▸ (same_side D P ear m).mp hc)

theorem no_overlap {i j : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (hk : k≤D.B)
    {f : D.Face} (ear : Ear D f j) (he : face D j∈outsideFaces D P) :
    Disjoint (steps D i k) (steps D j 2) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  have eq : face D t=face D j := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht'
    have h := Finset.mem_range.mp hs
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · rfl
    · rw [path_step D j 0]; exact ear.same
  obtain ⟨g,hg,dir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (arc_on_cap D hk P ht)).1
  have belong := directed_edge_unique D.normalizedCover g (face D t) _ dir (directed D t)
  exact (Finset.mem_sdiff.mp he).2 ((belong.trans eq) ▸ hg)

/-- An original pure owner face outside an occupied cap cannot coexist with it at
sixteen owners, even when the ear and the cap meet at a common outer endpoint. -/
theorem no_outside_ear {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    (hk : k=2 ∨ k=3) (h16 : D.B=16) (hN : D.m≤30) (hU : D.rho<upperRadius)
    (non : (insideSites D P).Nonempty) (e : D.Face) (he : e∈outsideFaces D P) : ¬IsOwnerFace D e := by
  intro pure
  obtain ⟨j,f,Q,ear,fe,hf,fg,adj⟩ := outside_recipient D P he pure h16 hU
  have dis := no_overlap D P (by omega) ear (fe ▸ he)
  let A := outsidePair D i j k 2
  let F := (outsideFaces D P).erase e
  have efc : A.card=14-k := by
    rw [show A=Finset.univ\(steps D i k∪steps D j 2) from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint dis,steps_card D i (by omega),steps_card D j (by omega)]
    omega
  obtain ⟨z,hz⟩ := non
  have ccap := one_inside_count D (by omega) (by omega) P hz
  have tot := (diagram_faces D).2
  have ct : (outsideFaces D P).card+(capFaces D P).card=D.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have hf' : f∈F := Finset.mem_erase.mpr ⟨fg,hf⟩
  have cnt : (F.erase f).card≤38-k := by
    rw [Finset.card_erase_of_mem hf']; dsimp only [F]; rw [Finset.card_erase_of_mem he]; omega
  have cost := Finset.sum_le_sum (s:=F.erase f) (fun t _ => face_charge_le D hU t)
  change (∑ t∈F.erase f,faceAmount D t)≤_ at cost
  simp only [Finset.sum_const,nsmul_eq_mul] at cost
  have cmax := mul_le_mul_of_nonneg_right (show ((F.erase f).card:ℝ)≤((38-k:ℕ):ℝ) by exact_mod_cast cnt)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  have E1 := Finset.sum_erase_add F (faceAmount D) hf'
  have E2 := Finset.sum_erase_add (outsideFaces D P) (faceAmount D) he
  change (∑ t∈F,faceAmount D t)+faceAmount D e=_ at E2
  have full := Finset.sum_sdiff (Finset.subset_univ (capFaces D P)) (f:=faceAmount D)
  change (∑ t∈outsideFaces D P,faceAmount D t)+(∑ t∈capFaces D P,faceAmount D t)=_ at full
  have cap := cap_area D (by omega) (by omega) P
  have FF := full_flux D
  change (∑t,faceAmount D t)=_ at FF
  change (∑t∈capFaces D P,faceAmount D t)=_ at cap
  rw [cap,FF] at full
  have totalTurn := Finset.sum_sdiff (Finset.subset_univ (steps D i k∪steps D j 2)) (f:=edgeTurn D)
  rw [Finset.sum_union dis,steps_turn D P (by omega) (by omega) hU,steps_turn D Q (by omega) (by decide) hU,full_turns D] at totalTurn
  change (∑v∈A,edgeTurn D v)+_=2*Real.pi at totalTurn
  have angle := congrArg (fun x : ℝ=>1.584*x) totalTurn
  have totalCross := Finset.sum_sdiff (Finset.subset_univ (steps D i k∪steps D j 2)) (f:=edgeCross D)
  rw [Finset.sum_union dis,arc_cross_sum D (by omega : k≤D.B),arc_cross_sum D (by omega : 2≤D.B)] at totalCross
  change (∑v∈A,edgeCross D v)+_= _ at totalCross
  have bill (v : Fin D.B) : 1.584*edgeTurn D v≤edgeCross D v+0.3261 := by
    obtain ⟨h,hz,hu,H,eq⟩ := switch_angle_budget D hU v
    rw [show edgeCross D v=_ from eq]
    exact DiskCovering.N30.Lower.Classification.AngleSupport.affine_support valid.2.2 (by norm_num) (by norm_num) h hz hu H
  have outer := Finset.sum_le_sum (s:=A) (fun v _ => bill v)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,efc,nsmul_eq_mul] at outer
  have acc : (leafPrice k).accepted=true := hk.elim (fun h=>h ▸ valid.1) (fun h=>h ▸ valid.2.1)
  have leaf := DiskCovering.N30.Lower.Classification.ShortCaps.RodPrice.marked_rods D P hk hU (leafPrice k) acc rfl
  dsimp only at leaf
  change 1.584*DiskCovering.Geometry.Basic.SignedAngle.value _ _-((leafPrice k).loss:ℝ)<_ at leaf
  let a := point D j 0
  let b := point D j 2
  have step₂ : path D j 2=N D (N D j) := by rw [path_step D j 1,path_step D j 0]; rfl
  have fee := ear_price D Q hU adj
  change 1.584*DiskCovering.Geometry.Basic.SignedAngle.value a b < cross a b+(rate:ℝ)*sqDist a b+(allowance:ℝ) at fee
  have specific := named_tangent D (s:=1.978) (u:=6.656) (by norm_num) (by norm_num) f ear.distinct ear.endpoints.1 ear.endpoints.2 hU
  rw [←step₂] at specific
  change faceAmount D f≤2*(intercept 1.978 6.656:ℝ)*upperRadius^2+
      2*(coefficient 1.978 6.656:ℝ)*sqDist a b at specific
  have rs : (rate:ℝ)= -2*(coefficient 1.978 6.656:ℝ) := by simp [rate]
  rw [rs] at fee
  have earA := ear_identity D ear
  have Fr : faceAmount D e=2*upperRadius^2*DiskCovering.N30.Lower.B16.StarFaceGeometry.area (face D j) upperRadius := by
    rw [←fe,show faceAmount D (face D j)=_ from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D _,DiskCovering.N30.Lower.B16.StarFaceGeometry.area,
        DiskCovering.N30.Lower.B16.StarFaceGeometry.area]
    field_simp [(DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  have flux : faceAmount D e=arcCross D j 0 2-cross a b := by
    rw [Fr,earA]
    have step₁ : path D j 1 = N D j := path_step D j 0
    have step₀ : path D j 0 = j := rfl
    simp only [arcCross,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,a,b,point,step₀,step₁,step₂]
  have gap : ((14-k:ℕ):ℝ)*0.3261+((leafPrice k).loss:ℝ)+(allowance:ℝ)+
      ((38-k:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+2*(intercept 1.978 6.656:ℝ)*upperRadius^2<1.584*(2*Real.pi) := by
    rcases hk with rfl|rfl <;> norm_num [allowance,leafPrice,DiskCovering.N30.Lower.Classification.AngleSupport.charge,intercept,upperRadius,upperRadiusQ] <;>
      linarith only [Real.pi_gt_d6]
  linarith only [cost,cmax,E1,E2,full,totalCross,angle,outer,leaf,fee,specific,flux,gap]

/-- Exact width of every occupied short cap at sixteen owners. -/
theorem tight_occupied {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (hk : k=2 ∨ k=3)
    (h16 : D.B=16) (hN : D.m≤30) (hU : D.rho<upperRadius) (non : (insideSites D P).Nonempty) :
    k=2 ∧ ∀ e∈outsideFaces D P,¬IsOwnerFace D e := by
  have none := no_outside_ear D P hk h16 hN hU non
  refine ⟨?_,none⟩
  rcases hk with h|rfl
  · exact h
  obtain ⟨f,hf,pure⟩ := (DiskCovering.N30.Lower.Classification.ShortCaps.MaxPrice.physical D P h16 hN hU).2 non
  exact (none f hf pure).elim

/-- Every actual sixteen-owner leaf is an original degree-four site with exactly
three consecutive owner neighbors and a two-step tight cap. No pure owner triangle
can occur anywhere in the original diagram. -/
theorem sixteen_leaf {p x : Fin D.m} (L : PhysicalLeaf D p x) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) :
    (neighbors D.center x).card=4 ∧ (∀ f : D.Face,¬IsOwnerFace D f) ∧
      ∃ (i : Fin D.B) (P : Bridge D i (path D i 2)),P.middle=p ∧ insideSites D P={x} ∧
        neighbors D.center x=insert p ((steps D i 3).image D.boundary.owner) := by
  obtain ⟨W,k,P,hm,_,ks,hs⟩ := actual_leaf_cap D L ⟨by omega,by omega⟩ hN hU
  have hit : x∈insideSites D P := by rw [hs]; simp
  obtain ⟨rfl,none⟩ := tight_occupied D P ks h16 hN hU ⟨x,hit⟩
  let S := insert p ((steps D W.a 3).image D.boundary.owner)
  have sub : neighbors D.center x⊆S := by
    intro z hz
    by_cases inner : z∈D.interiorSites
    · exact Finset.mem_insert.mpr (Or.inl (L.only_neighbor z inner (mem_neighbors.mp hz)))
    obtain ⟨j,hj⟩ := (D.owner_iff z).mp (by simpa [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites] using inner)
    obtain ⟨f,hxf,hzf⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 hz
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j,owner_on_closed_arc D P (inside_star D P hit f hxf) (hj ▸ hzf),hj⟩)
  have ct := Finset.card_insert_le p ((steps D W.a 3).image D.boundary.owner)
  rw [Finset.card_image_of_injective _ D.boundary.owner_injective,steps_card D W.a (by omega)] at ct
  change S.card≤3+1 at ct
  have lo := interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
    (Finset.mem_sdiff.mp L.leaf_mem).2
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨by have := Finset.card_le_card sub; omega,?_,W.a,P,hm,hs,eq⟩
  intro f pure
  by_cases cap : f∈capFaces D P
  · have edge (z : Fin D.m) (hz : z∈f.val) : VoronoiAdjacent D.center x z := by
      obtain ⟨j,hj⟩ := (D.boundary.owner_range z).mp (pure hz)
      apply mem_neighbors.mp
      rw [eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,owner_on_closed_arc D P cap (hj ▸ hz),hj⟩)
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
      (edge _ (f.labels_mem 0)) (edge _ (f.labels_mem 1)) (edge _ (f.labels_mem 2))
      (f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear 0 1 (by decide))
      (f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear 0 2 (by decide))
      (f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear 1 2 (by decide))
  · exact none f (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,cap⟩) pure

end
end DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
