module

public import DiskCovering.N28.Lower.B18.DeepBudget
public import DiskCovering.N28.Lower.B17.FourCutActual

@[expose] public section

namespace DiskCovering.N28.Lower.B17.UnmarkedSpan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar
open Minimality.OwnerEdgeTax Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.B17.FanSpan
open DiskCovering.N28.Lower.B17.FourCut (row row_edge slotOut)
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {Q : originalBlock A.root=interiorSites d} (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius)

private def cost (k : Fin C.count) := ownerCost C k+Minimality.OwnerEdgeTax.A-value (row hn k)

include ho in
private theorem rows_inj : Function.Injective (row (C:=C) hn) := by
  obtain ⟨F,hF⟩:=B18.DeepBudget.outer_embedding C hn ho
  have eq (k):F k=row hn k:=directed_edge_unique hn _ _ _ (hF k) (row_edge hn k)
  intro k l e; exact F.injective ((eq k).trans (e.trans (eq l).symm))

include ho in
theorem head (i : Fin A.rim.size) (j : Fin (A.advance i)) (hQ : originalBlock A.root=interiorSites d) :
    value (row hn (visit (base A i) j.val))=triangles (base A i) (point (d (A.rim.vertex i))) j.val := by
  let f:=A.middleFace i j
  let u:=visit (base A i) j.val
  have dj:=Classification.OuterEar.middle_directed A hQ ⟨i,j⟩
  simp only [A.ownerAt_iterate hQ ho,Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply'] at dj
  have dj' : (C.owner u,C.owner (C.next u))∈sides f := dj
  have same:=directed_edge_unique hn _ _ _ (row_edge hn u) dj'
  have hit:=A.middle_one_shell hQ i j
  have v:A.rim.vertex i∈f.val:=(Finset.mem_inter.mp (hit.symm ▸ Finset.mem_singleton_self _)).1
  have K:=corner_known A f dj' v (DiskCovering.N28.Lower.B17.FourCut.not_owner A i _) (DiskCovering.N28.Lower.B17.FourCut.not_owner A i _)
  rw [same]
  have area := Minimality.TwoSideCapacity.scaled_area K
  change _ = faceArea (node (base A i) j.val) (node (base A i) (j.val+1))
    (point (d (A.rim.vertex i)))
  simp only [node, visit_succ]
  exact area

include ho in
private theorem first_cost (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) (n : Nat) (hi:n≤A.advance i) :
    let a:=base A i
    let s:=point (d (A.rim.vertex i))
    (∑ j∈Finset.range n,cost hn (visit a j))=
      n*Minimality.OwnerEdgeTax.A+cross (node a 0) (node a n)/2-faceArea (node a 0) (node a n) s := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  induction n with
  | zero => simp [faceArea, cross]; ring
  | succ n ih =>
    have old:=ih (by omega)
    have localBound:=head A ho hn i ⟨n,by omega⟩ hQ
    change value (row hn (visit a n))=faceArea (node a n) (node a (n+1)) s at localBound
    dsimp only at old ⊢
    change (∑ j ∈ Finset.range (n+1), cost hn (visit a j)) =
      _ + cross (node a 0) (node a (n+1))/2 - faceArea (node a 0) (node a (n+1)) s
    change (∑ j ∈ Finset.range n, cost hn (visit a j)) =
      _ + cross (node a 0) (node a n)/2 - faceArea (node a 0) (node a n) s at old
    rw [Finset.sum_range_succ,old,cost,localBound]
    simp only [ownerCost,node,visit_succ,faceArea,cross,Nat.cast_succ]
    ring

include ho in
private theorem combined (h17 : C.count=17) (i : Fin A.rim.size) :
    let left:=A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
    let right:=A.rim.outsideFace i
    (∑ k : Fin C.count, cost hn k)+(2*Minimality.OwnerEdgeTax.A-value left-value right)≤37*Minimality.OwnerEdgeTax.A := by
  let left:=A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let right:=A.rim.outsideFace i
  let S:=(Finset.univ:Finset (Fin C.count)).image (row hn)
  let G:=insert left (insert right S)
  let loss (f:VoronoiFace d):=Minimality.OwnerEdgeTax.A-value f
  have oo (j):A.rim.outsideFace j∉S:=by
    intro h; obtain ⟨k,_,eq⟩:=Finset.mem_image.mp h; exact DiskCovering.N28.Lower.B17.FourCut.not_row A h17 hn j k eq.symm
  have add:(∑ f∈G,loss f)=loss left+loss right+∑ k:Fin C.count,loss (row hn k) := by
    simp [G,S,left,right,DiskCovering.N28.Lower.B17.FourCut.distinct_legs A i,oo,Finset.sum_image (fun _ _ _ _ eq=>rows_inj ho hn eq),add_assoc]
  have le:=Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) (Finset.subset_univ G) (fun f _ _=>sub_nonneg.mpr (face_max hn f))
  rw [add] at le
  have count:Fintype.card (VoronoiFace d)=37 := by
    rw [Fintype.card_coe]; have H:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,count] at le
  simp only [cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,total C hn]
  change _ + (2 * Minimality.OwnerEdgeTax.A - value left - value right) ≤ _
  norm_num only [Nat.cast_ofNat] at le
  linarith only [le]

include ho in
private theorem remaining (h17 : C.count=17) (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size)
    {n m : Nat} (sum:n+m=17) (hi:n≤A.advance i) :
    let a:=base A i
    let s:=point (d (A.rim.vertex i))
    let left:=A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
    let right:=A.rim.outsideFace i
    (∑ j∈Finset.range m,cost hn (visit a (n+j)))+cross (node a 0) (node a n)/2-faceArea (node a 0) (node a n) s+
       (2*Minimality.OwnerEdgeTax.A-value left-value right)≤(37-(n:ℝ))*Minimality.OwnerEdgeTax.A := by
  let a:=base A i
  have rest:=combined A ho hn h17 i
  have total : (∑ k : Fin C.count,cost hn k)=∑ j∈Finset.range 17,cost hn (visit a j) := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [visit_rotate h17 a]; exact ((rotate h17 a).sum_comp (cost hn)).symm
  rw [total,←sum,Finset.sum_range_add,first_cost A ho hn hQ i n hi] at rest
  linarith only [rest]

include ho hn in
private theorem leg_to (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) {n : Nat} (h:n≤A.advance i) :
    sqDist (node (base A i) n) (point (d (A.rim.vertex i)))≤4 := by
  have loc:=DiskCovering.N28.Lower.B17.FanSpan.close A hn hQ i ⟨n,by omega⟩
  rw [A.ownerAt_iterate hQ ho] at loc; exact loc

include ho hn in
private theorem lt_five (h17 : C.count=17) (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) :
    A.advance i<5 := by
  by_contra! large
  let a:=base A i
  have all:=remaining A ho hn h17 hQ i (by decide:5+12=17) large
  have pay:(∑ j∈Finset.range 12,ownerCost C (visit a (5+j)))≤∑ j∈Finset.range 12,cost hn (visit a (5+j)) := by
    apply Finset.sum_le_sum; intro j _
    unfold cost; linarith only [face_max hn (row hn (visit a (5+j)))]
  apply five_cut hn h17 a (A.rim.vertex i) (leg_to A ho hn hQ i (Nat.zero_le _)) (leg_to A ho hn hQ i large)
  linarith only [all,pay,face_max hn (A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)),face_max hn (A.rim.outsideFace i)]

include ho hn in
/-- Original arc spans in any saturated seventeen-owner annulus without OOO
faces are at most three, including when its inner rim has ten shell sites. -/
theorem at_most_three (h17 : C.count=17) (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) :
    A.advance i≤3 := by
  by_contra! large
  have h4:A.advance i=4:=by have h:=lt_five A ho hn h17 hQ i; omega
  let a:=base A i
  let j:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  let left:=A.rim.outsideFace j
  let right:=A.rim.outsideFace i
  have ee:A.supportOwner i=visit a 4 := by
    have loc:=A.ownerAt_iterate hQ ho i (Fin.last _)
    rw [A.ownerAt_last,Fin.val_last,h4] at loc; exact loc
  obtain ⟨x,hx,ax⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn left (u:=C.owner a) (v:=A.rim.vertex i)
    (by change C.owner (base A i) ∈ left.val; rw [base,A.supportOwner_eq]; simp [left,j,A.rim.outside_vertices])
    (by change A.rim.vertex i ∈ (A.rim.outsideFace j).val
        rw [A.rim.outside_vertices, show finRotate A.rim.size j = i from Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (DiskCovering.N28.Lower.B17.FourCut.not_owner A i _).symm
  obtain ⟨y,hy,ay⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn right (u:=C.owner (visit a 4)) (v:=A.rim.vertex i)
    (by rw [←ee,A.supportOwner_eq]; simp [right,A.rim.outside_vertices])
    (by simp [right,A.rim.outside_vertices]) (DiskCovering.N28.Lower.B17.FourCut.not_owner A i _).symm
  let tax (k:Fin 13):=Minimality.OwnerEdgeTax.A-value (row hn (rotate h17 a (slotOut k)))
  apply DiskCovering.N28.Lower.B17.FourCut.four_cut hn h17 a (A.rim.vertex i) tax (fun _=>false) (fun _=>rfl)
    (by intro _ _ h; contradiction) x y hx hy
  have all:=remaining A ho hn h17 hQ i (by decide:4+13=17) h4.ge
  have same : (∑ k∈Finset.range 13,cost hn (visit a (4+k)))=
      ∑ k : Fin 13, (ownerCost C (rotate h17 a (slotOut k)) + tax k) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [show visit a (4+k.val)=rotate h17 a (slotOut k) from visit_rotate h17 a (slotOut k)]
    dsimp only [cost,tax]; ring
  dsimp only at all
  change (∑ k ∈ Finset.range 13, cost hn (visit a (4+k))) +
    cross (node a 0) (node a 4)/2 - faceArea (node a 0) (node a 4) (point (d (A.rim.vertex i))) +
    (2 * Minimality.OwnerEdgeTax.A - value left - value right) ≤ _ at all
  rw [same, ←ax, ←ay] at all
  simpa only [Nat.cast_ofNat, show (37-4 : ℝ) = 33 by norm_num] using all

end
end DiskCovering.N28.Lower.B17.UnmarkedSpan
