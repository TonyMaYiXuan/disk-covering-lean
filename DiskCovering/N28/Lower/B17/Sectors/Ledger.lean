module

public import DiskCovering.N28.Lower.B17.Sectors.OuterRows

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N28.Lower.B17.FanSpan DiskCovering.N28.Lower.B17.Several
open B16.OwnerCaps (fee edge)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable (L : LeafSector A) (h : C.count=17) (hn : NormalizedCover d upperRadius)

theorem suffix_sum {m : Nat} (small:m≤17) (v : I→ℝ) :
    (∑i∈extent m,v i)=DiskCovering.N28.Lower.B17.Several.segment v m (17-m):=by
  let f (i : Nat):I:=((m+i:Nat):I)
  have im : (Finset.range (17-m)).image f=extent m:=by
    ext i
    constructor
    · rintro k
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp k
      have ts:=Finset.mem_range.mp ht
      have sz:m+t<17:=by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change m≤(m+t)%17;rw [Nat.mod_eq_of_lt sz];omega⟩
    · intro k
      have l: m ≤ i.val:=(Finset.mem_filter.mp k).2
      refine Finset.mem_image.mpr ⟨i.val-m,Finset.mem_range.mpr (by have:=i.isLt;omega),Fin.ext ?_⟩
      change (m+(i.val-m))%17=i.val
      rw [Nat.add_sub_of_le l,Nat.mod_eq_of_lt i.isLt]
  have inj : Set.InjOn f ↑(Finset.range (17-m)):=by
    intro i hi j hj eq
    have ai:=Finset.mem_range.mp hi;have bj:=Finset.mem_range.mp hj
    have eq':(m+i)%17=(m+j)%17:=congrArg Fin.val eq
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq';omega
  rw [←im,Finset.sum_image inj]
  rfl

theorem suffix_fees :
    (∑i∈extent L.width,ownerCost C (DiskCovering.N28.Lower.B17.FanSpan.rotate h L.start i))=fee (visit L.start L.width) (17-L.width) :=by
  rw [suffix_sum (by have:=L.five;omega),DiskCovering.N28.Lower.B17.Several.segment,fee]
  apply Finset.sum_congr rfl
  intro k hk
  have sm:=Finset.mem_range.mp hk
  let j:I:=⟨L.width+k,by have:=L.five;omega⟩
  have id:(↑(L.width+k):I)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [B16.OwnerCaps.visits,id]
  exact congrArg (ownerCost C) (DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h L.start j).symm

abbrev leftFace:=A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim L.shell)
abbrev rightFace:=A.rim.outsideFace L.shell

include hn in
theorem legs :
    ∃ left right : DiskCovering.N28.Lower.B17.FourCut.Leg,
      left.squared=sqDist (node L.start 0) (point (d (A.rim.vertex L.shell))) ∧
      right.squared=sqDist (node L.start L.width) (point (d (A.rim.vertex L.shell))) ∧
      left.area=value (leftFace L) ∧ right.area=value (rightFace L) :=by
  let x:=A.rim.vertex L.shell
  let k:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim L.shell
  have lv:=A.rim.outside_vertices k
  have rv:=A.rim.outside_vertices L.shell
  obtain ⟨f,fl,fa⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn (leftFace L) (u:=C.owner L.start) (v:=x)
    (by
      change _ ∈ (A.rim.outsideFace k).val
      rw [L.left, lv]
      change A.rim.support k ∈ _
      simp)
    (by
      change x ∈ (A.rim.outsideFace k).val
      have next : finRotate A.rim.size k = L.shell :=
        Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim L.shell
      rw [lv, next]
      simp [x]) (DiskCovering.N28.Lower.B17.FourCut.not_owner A _ _).symm
  obtain ⟨g,gl,ga⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn (rightFace L) (u:=C.owner (visit L.start L.width)) (v:=x)
    (by change _∈(A.rim.outsideFace L.shell).val;rw [L.right,rv];simp)
    (by simp [rightFace,rv,x]) (DiskCovering.N28.Lower.B17.FourCut.not_owner A _ _).symm
  exact ⟨f,g,fl,gl,fa,ga⟩

private theorem upper :
    let U:=extent L.width
    let a:=L.start
    let K:=Minimality.OwnerEdgeTax.A
    (∑i∈U,(ownerCost C (DiskCovering.N28.Lower.B17.FanSpan.rotate h a i)+(K-value (charge h a hn i))))+
      edge a L.width-faceArea (node a L.width) (point (d (A.rim.vertex L.shell))) (node a 0)+
      (2*K-value (leftFace L)-value (rightFace L))≤(37-(L.faces.card:ℝ))*K :=by
  let a:=L.start
  let U:=extent L.width
  let K:=Minimality.OwnerEdgeTax.A
  let loss (f : VoronoiFace d):=K-value f
  let charged:=U.image (charge h a hn)
  let paid:=insert (leftFace L) (insert (rightFace L) charged)
  have off (k) : A.rim.outsideFace k∉L.faces:=B16.LowDegree.Exterior.outside_clear A _ L.small
    (fun u v e=>boundary_owners (L.edges ▸ e)) k
  have fresh (k) : A.rim.outsideFace k∉charged:=by
    intro mem
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp mem
    have sub : Classification.OuterEar.ownerSet (A.rim.outsideFace k)⊆{A.rim.support k}:=by
      intro x hx
      obtain ⟨member,outer⟩:=Finset.mem_inter.mp hx
      rw [A.rim.outside_vertices] at member
      simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
      have inner (t) : A.rim.vertex t∉unitBoundaryCells d:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem t)).1)
      exact (member.resolve_left (fun e=>inner _ (e ▸ outer))).resolve_left (fun e=>inner _ (e ▸ outer))
    have cnt:=Finset.card_le_card sub
    rw [←eq,charged_keys,Finset.card_image_of_injective _ (labels h a),Finset.card_singleton] at cnt
    have more:∀ (j:I) (k:Fin 3),2≤(key j k).card:=by decide +kernel
    exact (by have:=more j (kind h a j);omega)
  have sub:paid⊆Finset.univ \ L.faces:=by
    intro f fm
    apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp fm with rfl|more
    · exact off _
    rcases Finset.mem_insert.mp more with rfl|j
    · exact off _
    obtain ⟨i,ii,rfl⟩:=Finset.mem_image.mp j
    exact fun bad=>Nat.not_lt_of_ge (Finset.mem_filter.mp ii).2 ((charge_side L h hn i).mp bad)
  have sorted : (∑f∈paid,loss f)=loss (leftFace L)+loss (rightFace L)+∑i∈U,loss (charge h a hn i):=by
    have first:leftFace L∉insert (rightFace L) charged:=by
      rw [Finset.mem_insert];exact not_or.mpr ⟨DiskCovering.N28.Lower.B17.FourCut.distinct_legs A L.shell,fresh _⟩
    rw [Finset.sum_insert first,Finset.sum_insert (fresh _),Finset.sum_image (fun _ _ _ _ eq=>charged_injective h a hn eq)]
    ring
  have cap:=Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) sub (fun f _ _=>sub_nonneg.mpr (face_max hn f))
  have cnt:L.faces.card≤37:=by simpa only [Finset.card_univ,Sectors.face_count hn h] using Finset.card_le_univ L.faces
  rw [sorted] at cap
  have total:(∑f∈Finset.univ \ L.faces,loss f)=(37-(L.faces.card:ℝ))*K-outside a L.width (A.rim.vertex L.shell):=by
    simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Sectors.face_count hn h,nsmul_eq_mul,Nat.cast_sub cnt,Nat.cast_ofNat,L.rest,a]
  rw [total] at cap
  dsimp only
  rw [Finset.sum_add_distrib,suffix_fees L h]
  unfold outside at cap
  simp only [a, loss, K, U, node, visit, Function.iterate_zero_apply] at cap ⊢
  linarith only [cap]

/-- Only the original exterior paid faces and the two distinct original SSO
legs remain after deleting the short fan. Each unsplit ear contributes one
removed original face to the capacity. -/
theorem actual :
    let a:=L.start
    let U:=extent L.width
    let M:=marks h a
    let K:=Minimality.OwnerEdgeTax.A
    (∑i∈U∩ordinary M,cost h a hn i)+(∑i∈U∩M,cutCost h a hn i)+
      edge a L.width-faceArea (node a L.width) (point (d (A.rim.vertex L.shell))) (node a 0)+
      (2*K-value (leftFace L)-value (rightFace L))≤(37-(L.faces.card:ℝ)-((U∩M).card:ℝ))*K :=by
  let a:=L.start
  let U:=extent L.width
  let M:=marks h a
  let K:=Minimality.OwnerEdgeTax.A
  let v (i : I):=ownerCost C (DiskCovering.N28.Lower.B17.FanSpan.rotate h a i)+(K-value (charge h a hn i))
  let z (i : I):=if i∈U then v i else 0
  have pair (i : I) (m:i∈M):z i+z (i+1)=if i∈U then K+cutCost h a hn i else 0:=by
    have iff : i∈U ↔ i+1∈U:=by simpa only [U,extent,Finset.mem_filter,Finset.mem_univ,true_and,←Nat.not_lt] using (not_cut_tip L h hn m).not
    by_cases yes:i∈U
    · have y:=iff.mp yes
      have n:=space h a hn m
      have area: value (pick h a m).val=ownerCost C (DiskCovering.N28.Lower.B17.FanSpan.rotate h a i)+ownerCost C (DiskCovering.N28.Lower.B17.FanSpan.rotate h a (i+1))-chord h a i:=by
        simp only [value,(corner h a m).area,ownerCost,DiskCovering.N28.Lower.B17.FanSpan.rotate_next,chord,site,scale_cross,show i+1+1=i+2 by rw [add_assoc]; rfl]
        dsimp only [cross];ring
      have marked : i ∈ marks h a := m
      simp only [z, yes, y, ite_true, v, charge, cutCost, K]
      rw [dite_eq_left marked, dite_eq_right n, add_sub_cancel_right,
        dite_eq_left marked, dite_eq_left marked]
      linarith only [area]
    · have no : i+1 ∉ U := fun hj => yes (iff.mpr hj)
      simp [z, yes, no]
  have ord (i : I) (hi:i∈ordinary M) : z i=if i∈U then cost h a hn i else 0:=by
    obtain ⟨m,n⟩:=is_ordinary.mp hi
    have m' : i ∉ marks h a := m
    have n' : i-1 ∉ marks h a := n
    simp only [z, v, charge, dite_eq_right m', dite_eq_right n', cost, K]
    split <;> ring
  have split:=DiskCovering.N28.Lower.B17.Several.partition (fun _ m=>space h a hn m) z
  rw [Finset.sum_congr rfl pair,Finset.sum_congr rfl ord] at split
  have norm (s : Finset I) (f : I→ℝ) : (∑i∈s,if i∈U then f i else 0)=∑i∈U∩s,f i:=by
    rw [←Finset.sum_filter];congr 1;ext j;simp [and_comm]
  rw [norm, norm, norm] at split
  simp only [Finset.inter_univ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at split
  have bound:=upper L h hn
  dsimp only at bound ⊢
  change (∑ i ∈ U, v i) + edge a L.width -
    faceArea (node a L.width) (point (d (A.rim.vertex L.shell))) (node a 0) + _ ≤ _ at bound
  dsimp only [K,a,U,M] at *
  linarith only [bound,split]
end
end DiskCovering.N28.Lower.B17.Sectors
