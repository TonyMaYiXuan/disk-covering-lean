module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B17.FourCutFaces

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar
open Minimality.OwnerEdgeTax Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A hQ E)

theorem not_owner (i : Fin A.rim.size) (j : Fin C.count) : A.rim.vertex i≠C.owner j := by
  intro eq; exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)) (eq.symm ▸ C.owner_boundary j)

private theorem no_rim (i k : Fin A.rim.size) : A.rim.outsideFace k∉selected A T i := by
  have rim:=A.outer_two_shell k
  have grade:((A.rim.outsideFace k).val∩interiorSites d).card=2 := by
    rw [rim,Finset.card_pair (A.rim.consecutive_ne A.diagram.normalized k)]
  have dis : A.rim.outsideFace k∉inside A i := by
    intro hm
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp hm
    rw [←eq,A.middle_one_shell hQ] at grade; simp at grade
  have turn:A.rim.outsideFace k≠E.val := by
    intro eq
    have v:A.rim.vertex k∈E.val.val:=by rw [←eq,A.rim.outside_vertices]; simp
    exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)) (E.property v)
  by_cases h : i = T.cut.1
  · rw [selected, ite_eq_left h]
    exact fun hm => (Finset.mem_insert.mp hm).elim turn dis
  · rw [selected, ite_eq_right h]
    exact dis

theorem not_row (h17 : C.count=17) (hn : NormalizedCover d upperRadius)
    (k : Fin A.rim.size) (j : Fin C.count) : A.rim.outsideFace k≠row hn j := by
  intro h
  obtain ⟨l,r⟩:=row_members hn j
  rw [←h,A.rim.outside_vertices] at l r
  have pick (u : Fin C.count) (h : C.owner u∈({A.rim.vertex k,A.rim.vertex (finRotate A.rim.size k),A.rim.support k}:Finset _)) :
      C.owner u=A.rim.support k := by simpa only [Finset.mem_insert,Finset.mem_singleton,(not_owner A _ u).symm,false_or] using h
  have eq:=C.owner_injective ((pick j (by simpa [Finset.insert_comm,Finset.pair_comm] using l)).trans
     (pick _ (by simpa [Finset.insert_comm,Finset.pair_comm] using r)).symm)
  have v:=congrArg Fin.val eq; simp only [(boundary_next_eq_finRotate C),Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,h17] at v
  have z:=j.isLt; omega

def taxOf (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (i : Fin A.rim.size) (j : Fin 13) : ℝ :=
    if waived A T h17 i j then 0 else Minimality.OwnerEdgeTax.A-Minimality.TwoSideCapacity.value (row hn (idx A h17 i j))

theorem distinct_legs (i : Fin A.rim.size) :
    A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)≠A.rim.outsideFace i := by
  intro eq
  have e:=A.rimFace_injective eq
  have eq':=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i
  rw [e] at eq'
  exact (A.rim.consecutive_ne A.diagram.normalized i) (congrArg A.rim.vertex eq'.symm)

theorem taxed_budget (hn : NormalizedCover d upperRadius) (h17 : C.count=17)
    (hE : Fintype.card (OwnerFace d)=1) (i : Fin A.rim.size) (span : T.advances i=4) :
    let a:=DiskCovering.N28.Lower.B17.FanSpan.base A i
    let s:=point (d (A.rim.vertex i))
    (∑ j : Fin 13,(ownerCost C (idx A h17 i j)+taxOf A T hn h17 i j))+
      cross (node a 0) (node a 4)/2-faceArea (node a 0) (node a 4) s+
      (2*Minimality.OwnerEdgeTax.A-Minimality.TwoSideCapacity.value (A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))-Minimality.TwoSideCapacity.value (A.rim.outsideFace i))≤
      33*Minimality.OwnerEdgeTax.A := by
  let a:=DiskCovering.N28.Lower.B17.FanSpan.base A i
  let s:=point (d (A.rim.vertex i))
  let S:=selected A T i
  let fs (j : Fin 13):=row hn (idx A h17 i j)
  let I:=paidSet A T h17 i
  let left:=A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let right:=A.rim.outsideFace i
  let paid:=I.image fs
  let charged:=insert left (insert right paid)
  let loss (f : VoronoiFace d):=Minimality.OwnerEdgeTax.A-Minimality.TwoSideCapacity.value f
  have inj: Set.InjOn fs (↑I) := by
    intro j hj k hk e
    apply idx_inj A h17 i
    apply row_inj A T h17 hn hE _ _ e
    · simpa [I,paidSet,waived] using hj
    · simpa [I,paidSet,waived] using hk
  have skip (k) : A.rim.outsideFace k∉paid := by
    rintro p
    obtain ⟨j,_,h⟩:=Finset.mem_image.mp p
    exact not_row A h17 hn k _ h.symm
  have sub:charged⊆Sᶜ := by
    intro f hf
    change f∈insert left (insert right paid) at hf
    apply Finset.mem_compl.mpr
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact no_rim A T _ _
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact no_rim A T _ _
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    exact outside_not_inside A T h17 hn i span j
  have sumPaid : ∑ f∈paid,loss f=∑ j : Fin 13,taxOf A T hn h17 i j := by
    rw [show paid = I.image fs from rfl, Finset.sum_image (fun _ hj _ hk he => inj hj hk he)]
    change (∑ x ∈ Finset.univ.filter (fun j => waived A T h17 i j = false), loss (fs x)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:waived A T h17 i j=true <;> simp [fs,loss,taxOf,h]
  have sumCharge : ∑ f∈charged,loss f=loss left+loss right+∑ j : Fin 13,taxOf A T hn h17 i j := by
    simp [charged,distinct_legs A i,skip,sumPaid,left,right,add_assoc]
  have budget:=Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) sub
    (fun f _ _=>sub_nonneg.mpr (face_max hn f))
  have count : Fintype.card (VoronoiFace d)=37 := by
    rw [Fintype.card_coe]; have hh:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  have comp:Sᶜ.card=33 := by simp [Finset.card_compl,S,(selection A T i).1,span,count]
  rw [sumCharge] at budget
  simp only [loss, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, comp,
    Nat.cast_ofNat] at budget
  have split:=Finset.sum_add_sum_compl S Minimality.TwoSideCapacity.value
  have full:=area_total hn h17 a
  change (∑ j∈Finset.range (4+13),_)=_ at full
  rw [Finset.sum_range_add] at full
  have outer : (∑ j∈Finset.range 13,ownerCost C (visit a (4+j)))=
      ∑ j : Fin 13,ownerCost C (idx A h17 i j) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _; exact congrArg (ownerCost C) (visit_rotate h17 a (slotOut j))
  rw [outer] at full
  have hfan:=polygon_sum A T h17 i
  rw [span] at hfan
  have hx : (∑ j∈Finset.range 4,triangles a s j)=
      (∑ j∈Finset.range 4,ownerCost C (visit a j)) +
       (cross (node a 4) s+cross s (node a 0))/2 := by
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,triangles,node,ownerCost,visit_succ,faceArea,cross]; ring
  rw [hx] at hfan
  change (∑ f ∈ S, Minimality.TwoSideCapacity.value f) =
    (∑ j ∈ Finset.range 4, ownerCost C (visit a j)) +
      (cross (node a 4) s + cross s (node a 0))/2 at hfan
  change (∑ j : Fin 13, (ownerCost C (idx A h17 i j) + taxOf A T hn h17 i j)) +
    cross (node a 0) (node a 4)/2 -
    (cross (node a 0) (node a 4) + cross (node a 4) s + cross s (node a 0))/2 +
    (2*Minimality.OwnerEdgeTax.A - Minimality.TwoSideCapacity.value left - Minimality.TwoSideCapacity.value right) ≤ _
  rw [Finset.sum_add_distrib]
  linarith only [budget, split, hfan, full]

theorem from_members (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) {u v : Fin 28}
    (hu:u∈f.val) (hv:v∈f.val) (uv:u≠v) : ∃ l : Leg,l.squared=sqDist (point (d u)) (point (d v)) ∧ l.area=Minimality.TwoSideCapacity.value f := by
  obtain ⟨k,edge⟩:=outgoing f hu
  obtain ⟨t,K⟩:=corner_of_edge hn f edge
  have directed : (u,v)∈sides f ∨ (v,u)∈sides f := by
    rw [K.vertices] at hv
    have rem: v∈({k,t}:Finset _):=(Finset.mem_insert.mp hv).resolve_left uv.symm
    rcases Finset.mem_insert.mp rem with e|e
    · left; simpa [e] using edge
    · right; rw [Finset.mem_singleton.mp e,K.edges]; simp
  have raw {a b : Fin 28} (ab:(a,b)∈sides f) : ∃ l : Leg,l.squared=sqDist (point (d a)) (point (d b)) ∧ l.area=Minimality.TwoSideCapacity.value f := by
    obtain ⟨x,y,n0,n4,hx,hy,val⟩:=side_data hn ab
    exact ⟨⟨_,x,y,_,n0,n4,hx,hy,val,face_max hn f⟩,rfl,rfl⟩
  rcases directed with h|h
  · exact raw h
  · obtain ⟨l,hs,ha⟩:=raw h; exact ⟨l,hs.trans (sqDist_swap _ _),ha⟩

theorem legs (hn : NormalizedCover d upperRadius) (i : Fin A.rim.size) (span:T.advances i=4) :
    let a:=DiskCovering.N28.Lower.B17.FanSpan.base A i
    let s:=point (d (A.rim.vertex i))
    ∃ x y : Leg,x.squared=sqDist (node a 0) s ∧ y.squared=sqDist (node a 4) s ∧
      x.area=Minimality.TwoSideCapacity.value (A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) ∧ y.area=Minimality.TwoSideCapacity.value (A.rim.outsideFace i) := by
  let j:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  have before:=A.rim.outside_vertices j
  have after:=A.rim.outside_vertices i
  have ee : A.supportOwner i=visit (DiskCovering.N28.Lower.B17.FanSpan.base A i) 4 := by simpa [span,visit,DiskCovering.N28.Lower.B17.FanSpan.base] using T.support_advance i
  obtain ⟨x,hx,ax⟩:=from_members hn (A.rim.outsideFace j) (u:=C.owner (DiskCovering.N28.Lower.B17.FanSpan.base A i)) (v:=A.rim.vertex i)
    (by rw [DiskCovering.N28.Lower.B17.FanSpan.base, A.supportOwner_eq, before]; simp [j])
    (by rw [before, show finRotate A.rim.size j = i from Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (not_owner A i _).symm
  obtain ⟨y,hy,ay⟩:=from_members hn (A.rim.outsideFace i) (u:=C.owner (visit (DiskCovering.N28.Lower.B17.FanSpan.base A i) 4)) (v:=A.rim.vertex i)
    (by rw [←ee,A.supportOwner_eq,after]; simp) (by rw [after]; simp) (not_owner A i _).symm
  exact ⟨x,y,hx,hy,ax,ay⟩

end
end DiskCovering.N28.Lower.B17.FourCut
