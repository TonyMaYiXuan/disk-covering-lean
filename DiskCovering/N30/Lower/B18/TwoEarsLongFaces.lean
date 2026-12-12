module

public import DiskCovering.N30.Lower.B18.TwoEarsLongPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

private theorem pair_price {d : ℝ} (hd : 0≤d) (hu : d≤1) : chordCapacity 0 d+chordCapacity (-1) d≤1.645:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=1) (by norm_num) hd hu
  · intro a h
    linarith only [half_support h]
  · intro a low _
    by_cases h : a≤1
    · linarith only [Real.sin_le low,h]
    · linarith only [Real.sin_le_one a,le_of_not_ge h]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem core_pairs (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (z : Fin M.diagram.B) :
    let D:=M.diagram
    let C:=O D z
    let c:=fun f : D.Face=>area f upperRadius-angleAt C f
    (∑f∈layer D (Q D) 3,c f)+(∑f∈layer D (Q D) 2,c f)≤
      22*1.2993+(1.645-2*1.2993)*((spokes M P z).card:ℝ):=by
  let D:=M.diagram
  let C:=O D z
  let V:=spokes M P z
  let I:=V.image P.insideFace
  let J:=V.image P.outsideFace
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let c:=fun f : D.Face=>area f upperRadius-angleAt C f
  have ic : I.card=V.card:=Finset.card_image_of_injOn (inside_injective M P z)
  have jc : J.card=V.card:=Finset.card_image_of_injective _ (rim_faces_injective M P)
  have fin : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr ((P.inside_subset i).trans whole.subset)
  have gout : J⊆G:=by rw [show J=B16.StarFaceGeometry.star D.center C∩G from (interior M P whole z).1.symm];exact Finset.inter_subset_right
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have line (i : Fin P.size) (hi : i∈V) :
      c (P.insideFace i)+c (P.outsideFace i)≤1.645:=by
    let O₁:=Finset.univ\Q D
    have cl : P.support i=C:=(Finset.mem_filter.mp hi).2
    have no (k : Fin P.size) : P.vertex k∉O₁:=fun h=>(Finset.mem_sdiff.mp h).2 (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1)
    have co : C∈O₁:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out D z⟩
    have only : (P.outsideFace i).val∩O₁={C}:=by
      rw [P.outside_vertices,cl]
      ext u
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e,m⟩;exact (e.resolve_left (fun h=>no _ (h ▸ m))).resolve_left (fun h=>no _ (h ▸ m))
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),co⟩
    have eq : sector D O₁ (P.outsideFace i)=angleAt C (P.outsideFace i):=by rw [sector_on,only,Finset.sum_singleton]
    have one : area (P.insideFace i) upperRadius+
        (area (P.outsideFace i) upperRadius-sector D O₁ (P.outsideFace i))≤1.645:=by
      by_cases shell : P.insideFace i∈shellTriangles D
      · have b:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P 0 1 1.645 (fun _=>pair_price) whole i shell
        simpa only [zero_mul,add_zero,one_mul] using b
      have b:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites D.center) (p:=1) (q:=0)
        (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
        (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
        (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole shell).1 (fun _=>pair_price)
      simpa only [zero_mul,add_zero,one_mul] using b
    rw [eq] at one
    dsimp only [c]
    linarith only [one,lower_angle D C (P.insideFace i)]
  have sum:=Finset.sum_le_sum (s:=V) (fun i hi=>line i hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at sum
  have si : (∑i∈V,c (P.insideFace i))=∑f∈I,c f:=(Finset.sum_image (inside_injective M P z)).symm
  have so : (∑i∈V,c (P.outsideFace i))=∑f∈J,c f:=(Finset.sum_image (rim_faces_injective M P).injOn).symm
  rw [si,so] at sum
  have rest (S : Finset D.Face) : (∑f∈S,c f)≤(S.card:ℝ)*1.2993:=by
    have each (f : D.Face) : c f≤1.2993:=by
      dsimp only [c]
      linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f (f.labels_mem 0),(ten_supports (angle_domain (f.labels_mem 0))).1,lower_angle D C f]
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) (fun f _=>each f)
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by dsimp only [G,D];rw [←whole];exact (two_count M P whole).trans size
  have ci : ((F\I).card:ℝ)+(I.card:ℝ)=F.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card fin
  have co : ((G\J).card:ℝ)+(J.card:ℝ)=G.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card gout
  rw [ic,fc] at ci
  rw [jc,gc] at co
  push_cast at ci co
  dsimp only [V] at *
  change (∑f∈F,c f)+(∑f∈G,c f)≤_
  linarith only [sum,rest (F\I),rest (G\J),ci,co,Finset.sum_sdiff (f:=c) fin,Finset.sum_sdiff (f:=c) gout]

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan
